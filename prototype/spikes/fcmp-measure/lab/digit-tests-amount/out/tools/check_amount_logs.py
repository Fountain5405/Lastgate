# Independent arithmetic check of the fcmp-digit-tests-amount logs (pure Python integers; runs no
# upstream code). Usage: python3 -I check_amount_logs.py <run dir>   (prints a table; exit 0 if
# every arithmetic check holds). Importable: parse_cases(), parse_sweep().
import re, sys, pathlib
q = 2**252 + 27742317777372353535851937790883648493
p = 2**255 - 19
N, FIX = 253, 65
T64 = 2**64

def sint(s):
    return -int(s[1:], 16) if s.startswith('-') else int(s, 16)

def parse_cases(path):
    log = pathlib.Path(path).read_text(errors='replace')
    assert int(re.findall(r'AMOUNT_PARAM q=0x([0-9a-f]+)', log)[0], 16) == q
    assert int(re.findall(r'AMOUNT_PARAM p=0x([0-9a-f]+)', log)[0], 16) == p
    assert N * 2**(FIX - 1) < q
    body = log.split('AMOUNT_SUMMARY begin')[0]
    cases = []
    for c in re.split(r'(?=AMOUNT_CASE name=)', body)[1:]:
        m = re.match(r'AMOUNT_CASE name=(\S+) a=(-?\d+) S=a\+2\^64=0x([0-9a-f]+) digits_source="([^"]*)" '
                     r'library_added_modulus=(\S+) library_top_index=(\d+) fix=(.*?) pin=(\S+) digit_sum=(\d+) '
                     r'top_nonzero_index=(\d+) v_integer=0x([0-9a-f]+) v_minus_2\^64_integer=(-?0x[0-9a-f]+) '
                     r'v_minus_2\^64_mod_p=0x([0-9a-f]+)', c)
        assert m, c[:200]
        d = dict(name=m[1], a=int(m[2]), S=int(m[3], 16), source=m[4], lib_mod=m[5], lib_top=int(m[6]),
                 fix=(m[7] != 'none'), pin=m[8], digit_sum=int(m[9]), top=int(m[10]), v_int=int(m[11], 16),
                 diff_int=sint(m[12]), diff_mod_p=int(m[13], 16))
        digits = [int(x, 16) for x in re.findall(r'AMOUNT_DIGITS name=\S+ hex_d0_first=\[([0-9a-f,]+)\]', c)[0].split(',')]
        d['digits'] = digits
        # arithmetic on the intended digits
        assert d['S'] == d['a'] + T64, d['name']
        assert len(digits) == N and sum(digits) == d['digit_sum'], d['name']
        val = sum(x << i for i, x in enumerate(digits))
        assert val == d['v_int'] and val % q == d['S'] % q, d['name']
        assert val - T64 == d['diff_int'] and (val - T64) % p == d['diff_mod_p'], d['name']
        assert max(i for i, x in enumerate(digits) if x) == d['top'], d['name']
        d['value_is'] = 'S' if val == d['S'] else ('S+q' if val == d['S'] + q else 'other')
        # what the prover committed to and tied v to
        pv = re.findall(r'DIGIT_TEST P v=0x([0-9a-f]+)', c)
        pd = re.findall(r'DIGIT_TEST P committed_digits_hex_d0_first=\[([0-9a-f,]+)\]', c)
        d['prover_logged'] = bool(pv)
        if pv:
            assert len(pv) == 1 and len(pd) == 1, d['name']
            assert [int(x, 16) for x in pd[0].split(',')] == digits, d['name']
            assert int(pv[0], 16) == val % p, d['name']
        pc = re.findall(r'DIGIT_TEST P circuit: fix_k=(\S+) zero_constraints=(\d+) v_pub=(\S+)', c)
        vc = re.findall(r'DIGIT_TEST V circuit: fix_k=(\S+) zero_constraints=(\d+) v_pub=(\S+)', c)
        for cc in pc + vc:
            assert (cc[0] == 'Some(65)' and cc[1] == str(N - FIX)) if d['fix'] else (cc[0] == 'None' and cc[1] == '0'), d['name']
            assert (cc[2] == 'none') == (d['pin'] == 'none'), d['name']
        if pc and vc:
            assert pc[0] == vc[0], d['name']
        r = re.findall(r'DIGIT_RESULT name=' + re.escape(d['name']) + r' built=(.*?) verify=(.*?) expected=(\S+) as_expected=(\S+)', c)
        assert len(r) == 1, d['name']
        d['built'], d['verify'], d['expected'], d['as_expected'] = r[0]
        d['panics'] = re.findall(r"panicked at ([^\n]*)\n([^\n]*)", c)
        cases.append(d)
    return cases

def parse_sweep(path):
    log = pathlib.Path(path).read_text(errors='replace')
    rows = re.findall(r'SWEEP i=(\d+) S=0x([0-9a-f]+) digit_sum=(\d+) top_nonzero_index=(\d+) integer_value=(\S+) divisor=(\S+)', log)
    param = re.findall(r'SWEEP_PARAM ([^\n]*)', log)[0]
    summ = re.findall(r'SWEEP_SUMMARY ([^\n]*)', log)[0]
    S = [int(r[1], 16) for r in rows]
    assert [int(r[0]) for r in rows] == list(range(len(rows)))
    assert S[0] == T64 and S[1] == 2 * T64 - 1 and all(T64 <= s < 2 * T64 for s in S)
    t = dict(total=len(rows),
             bad_sum=sum(int(r[2]) != N for r in rows),
             high=sum(int(r[3]) >= FIX for r in rows),
             modulus=sum(r[4] == 'S+q' for r in rows),
             other=sum(r[4] == 'other' for r in rows),
             unusable=sum(r[5] == 'NOT-USABLE' for r in rows),
             panicked=sum(r[5].startswith('PANICKED') for r in rows),
             distinct=len(set(S)), top_min=min(int(r[3]) for r in rows), top_max=max(int(r[3]) for r in rows))
    m = re.match(r'total=(\d+) digit_sum_not_NUM_BITS=(\d+) weight_at_or_above_65=(\d+) library_added_modulus=(\d+) '
                 r'integer_value_neither_S_nor_S_plus_q=(\d+) no_usable_divisor=(\d+) divisor_panicked=(\d+)', summ)
    assert tuple(int(x) for x in m.groups()) == (t['total'], t['bad_sum'], t['high'], t['modulus'], t['other'], t['unusable'], t['panicked'])
    t['param'], t['summary'] = param, summ
    return t

def fmt(n):
    if abs(n) < 10**24:
        return str(n)
    return ('-' if n < 0 else '') + hex(abs(n))

if __name__ == '__main__':
    run = pathlib.Path(sys.argv[1])
    t = parse_sweep(run / 'sweep-stderr.log')
    print('sweep:', {k: v for k, v in t.items() if k not in ('param', 'summary')})
    for d in parse_cases(run / 'cases-stderr.log'):
        print(f"{d['name']:36s} a={fmt(d['a']):>24s} digits={d['value_is']:4s} fix={'yes' if d['fix'] else 'no ':3s} pin={d['pin']:9s} "
              f"top={d['top']:3d} v-2^64={fmt(d['diff_int'])} built={d['built'][:34]:34s} verify={d['verify'].split(' ')[0]:8s} as_expected={d['as_expected']}")
    print('all arithmetic checks passed')
