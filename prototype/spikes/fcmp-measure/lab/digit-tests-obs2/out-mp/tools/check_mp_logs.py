# Independent arithmetic check of the fcmp-digit-tests-obs2-mp logs (pure Python integers; runs
# no upstream code). Usage: python3 -I -B check_mp_logs.py <run dir>
# Letters as in the brief: p = the Ed25519 group order, q = the circuit field.
import re, sys, pathlib
p = 2**252 + 27742317777372353535851937790883648493
q = 2**255 - 19
N, FIX, T64 = 253, 65, 2**64
MINUS_ONE = q - 1

def parse(path):
    log = pathlib.Path(path).read_text(errors='replace')
    assert int(re.findall(r'MP_PARAM q=0x([0-9a-f]+)', log)[0], 16) == q
    assert int(re.findall(r'MP_PARAM p=0x([0-9a-f]+)', log)[0], 16) == p
    assert int(re.findall(r'MP_PARAM minus_one=0x([0-9a-f]+)', log)[0], 16) == MINUS_ONE
    params = re.findall(r'MP_PARAM m=(\d+) m_p=0x([0-9a-f]+) ScalarDecomposition::new\(m p mod p\)=(\S+) test_helper_digits_all_below_index_65=(\S+)', log)
    assert [(int(m), int(v, 16), a, b) for m, v, a, b in params] == [(1, p, 'None', 'None'), (2, 2 * p, 'None', 'None')]
    body, summary = log.split('OBS2_SUMMARY begin')
    n_summary = int(re.findall(r'OBS2_SUMMARY end cases=(\d+)', summary)[0])
    cases = []
    for c in re.split(r'(?=MP_CASE name=|MP_NOT_BUILT name=)', body)[1:]:
        if c.startswith('MP_NOT_BUILT'):
            m = re.match(r'MP_NOT_BUILT name=(\S+) shape=(\S+) m=(\d+) j=(\d+) want_e_j=(\S+) fix=(.*?) brief_expects="([^"]*)" reason="([^"]*)"', c)
            assert m, c[:200]
            d = dict(name=m[1], shape=m[2], m=int(m[3]), j=int(m[4]), want_zero=(m[5] == '0'), fix=(m[6] != 'none'), brief=m[7],
                     reason=m[8], outcome='NOT BUILT', built='no', panics=[], no_vector=True)
            assert 'DIGIT_RESULT' not in c and 'OBS2_PANIC' not in c
            cases.append(d)
            continue
        m = re.match(r'MP_CASE name=(\S+) shape=(\S+) m=(\d+) j=(\d+) want_e_j=(\S+) e_j=(\d+) d_j=0x([0-9a-f]+) keep_digit=(\S+) '
                     r'e_digit_sum=(\d+) e_max_digit=(\d+) e_top_nonzero_index=(\d+) e_integer_value=0x([0-9a-f]+) divisor_points=(\d+) '
                     r'divisor_y_coefficients=(\d+) divisor_yx_coefficients=(\d+) divisor_x_coefficients=(\d+)', c)
        assert m, c[:300]
        d = dict(name=m[1], shape=m[2], m=int(m[3]), j=int(m[4]), want_zero=(m[5] == '0'), e_j=int(m[6]), d_j=int(m[7], 16),
                 keep=(m[8] == 'true'), divisor_points=int(m[13]), divisor_sizes=(int(m[14]), int(m[15]), int(m[16])), no_vector=False)
        j, mm = d['j'], d['m']
        # e: ordinary digits with value m p, digit sum NUM_BITS, e_j as wanted
        e = [0] * N
        for item in re.findall(r'MP_E name=\S+ nonzero_index:decimal=\[([0-9:,]*)\]', c)[0].split(','):
            i, x = item.split(':'); e[int(i)] = int(x)
        d['e'] = e
        assert sum(e) == N == int(m[9]) == d['divisor_points'] and max(e) == int(m[10]), d['name']
        assert max(i for i, x in enumerate(e) if x) == int(m[11]), d['name']
        assert sum(x << i for i, x in enumerate(e)) == mm * p == int(m[12], 16), d['name']
        assert e[j] == d['e_j'] and (e[j] == 0) == d['want_zero'], d['name']
        # the harness's own line for the committed digits
        o = re.search(r'OBS2_CASE name=(\S+) shape=(\S+) P="([^"]*)" digits_source="([^"]*)" divisor="([^"]*)" fix=(.*?) '
                      r'brief_expects="([^"]*)" nonzero_digit_count=(\d+) digits_equal_to_minus_one=(\d+) v=0x([0-9a-f]+) '
                      r'v_minus_2\^64=0x([0-9a-f]+)', c)
        assert o and o[1] == d['name'] and o[2] == d['shape'] and o[3] == f'-2^{j} G', d['name']
        d['fix'], d['brief'] = (o[6] != 'none'), o[7]
        digits = [0] * N
        for item in filter(None, re.findall(r'OBS2_DIGITS name=\S+ nonzero_index:hex=\[([0-9a-f:,]*)\]', c)[0].split(',')):
            i, h = item.split(':'); digits[int(i)] = int(h, 16)
        d['digits'] = digits
        d['nz'] = [(i, x) for i, x in enumerate(digits) if x]
        want_dj = e[j] if d['keep'] else (e[j] - 1) % q
        assert digits == [want_dj if i == j else e[i] for i in range(N)] and d['d_j'] == want_dj, d['name']
        d['minus_ones'] = sum(x == MINUS_ONE for x in digits)
        assert d['minus_ones'] == int(o[9]) == (1 if (e[j] == 0 and not d['keep']) else 0) and len(d['nz']) == int(o[8]), d['name']
        # v in the circuit field, and as an integer with the -1 digit read as -1
        v_field = sum(x << i for i, x in enumerate(digits)) % q
        v_int = mm * p - (0 if d['keep'] else (1 << j))
        assert 0 <= v_int - T64 and v_int < q and v_field == v_int == int(o[10], 16), d['name']
        assert int(o[11], 16) == (v_int - T64) % q == v_int - T64, d['name']
        d['v'] = v_int
        assert d['keep'] or (v_int % p == p - (1 << j) and (v_int - T64) % p == p - (1 << j) - T64), d['name']
        d['above_fix'] = sum(1 for i, x in enumerate(digits) if x and i >= FIX)
        assert d['above_fix'] > 0, d['name']
        d['panics'] = re.findall(r'OBS2_PANIC location=(\S+) message="([^\n]*)"', c)
        pv = re.findall(r'DIGIT_TEST P v=0x([0-9a-f]+)', c)
        pd = re.findall(r'DIGIT_TEST P committed_digits_hex_d0_first=\[([0-9a-f,]+)\]', c)
        d['prover_logged'] = bool(pv)
        if pv:   # the prover's own log of what it committed to must be these digits and this v
            assert [int(x, 16) for x in pd[0].split(',')] == digits and int(pv[0], 16) == v_field, d['name']
        circ = re.findall(r'DIGIT_TEST [PV] circuit: fix_k=(\S+) zero_constraints=(\d+) v_pub=(\S+)', c)
        for cc in circ:
            assert cc == (('Some(65)', str(N - FIX), 'none') if d['fix'] else ('None', '0', 'none')), d['name']
        r = re.findall(r'DIGIT_RESULT name=' + re.escape(d['name']) + r' built=(.*?) verify=(.*?) expected=(\S+) as_expected=(\S+)', c)
        assert len(r) == 1, d['name']
        d['built'], d['verify'], d['expected'], d['as_expected'] = r[0]
        d['outcome'] = ('ACCEPTED' if d['verify'].startswith('ACCEPTED') else 'REJECTED') if d['built'] == 'yes' else 'NOT BUILT'
        cases.append(d)
    assert n_summary == len(cases)
    return cases

if __name__ == '__main__':
    cases = parse(pathlib.Path(sys.argv[1]) / 'mp_cases-stderr.log')
    for d in cases:
        if d['no_vector']:
            print(f"{d['name']:36s} m={d['m']} j={d['j']:3d} NOT BUILT  {d['reason']}")
            continue
        loc = d['panics'][0][0] if d['panics'] else ''
        print(f"{d['name']:36s} m={d['m']} j={d['j']:3d} fix={'yes' if d['fix'] else 'no ':3s} e_j={d['e_j']} -1 digits={d['minus_ones']} nonzero={len(d['nz']):3d} "
              f"at>=65:{d['above_fix']:3d} {d['outcome']:9s} {d['built'][:52]:52s} {loc} as_expected={d['as_expected']}")
    print('all arithmetic checks passed')
