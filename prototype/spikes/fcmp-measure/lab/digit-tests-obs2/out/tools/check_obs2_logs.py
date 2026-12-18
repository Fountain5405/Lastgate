# Independent arithmetic check of the fcmp-digit-tests-obs2 logs (pure Python integers; runs no
# upstream code). Usage: python3 -I -B check_obs2_logs.py <run dir>
import re, sys, pathlib
ORDER = 2**252 + 27742317777372353535851937790883648493      # Ed25519's prime order (the brief's p)
FIELD = 2**255 - 19                                           # the C1 circuit field (the brief's q)
HELIOS = 0x7ffffffffffffffffffffffffffffffff735481d1969f317f9850b68df11df53
N, FIX, T64 = 253, 65, 2**64
MINUS_ONE = FIELD - 1

def probable_prime(n):
    if n < 2: return False
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def table_hits(order, kmax=510):
    return [(k, s) for k in range(1, kmax + 1) for s, t in (('+1', 1), ('-1', order - 1)) if pow(2, k, order) == t]

def parse_table(path):
    log = pathlib.Path(path).read_text(errors='replace')
    rows = re.findall(r'TABLE_CHECK curve=(.*?) order=0x([0-9a-f]+) NUM_BITS=(\d+) k_range=1\.\.=(\d+) hits=(\d+) \[(.*?)\] table_entries=(\d+) distinct_x_coordinates=(\d+)', log)
    out = []
    for name, order, bits, kmax, hits, hitlist, entries, distinct in rows:
        order = int(order, 16)
        py = table_hits(order, int(kmax))
        assert len(py) == int(hits), name          # the log's count equals Python's own count
        out.append(dict(name=name, order=order, bits=int(bits), kmax=int(kmax), hits=int(hits), hitlist=hitlist,
                        entries=int(entries), distinct=int(distinct), prime=probable_prime(order), py_hits=py))
    assert [r['order'] for r in out] == [HELIOS, FIELD, ORDER]
    return out

def parse_cases(path):
    log = pathlib.Path(path).read_text(errors='replace')
    assert int(re.findall(r'OBS2_PARAM circuit_field=0x([0-9a-f]+)', log)[0], 16) == FIELD
    assert int(re.findall(r'OBS2_PARAM group_order=0x([0-9a-f]+)', log)[0], 16) == ORDER
    assert int(re.findall(r'OBS2_PARAM minus_one=0x([0-9a-f]+)', log)[0], 16) == MINUS_ONE
    builder = re.findall(r'OBS2_BUILDER name=(\S+) ([^\n]*)', log)
    body = log.split('OBS2_SUMMARY begin')[0]
    cases = []
    for c in re.split(r'(?=OBS2_CASE name=)', body)[1:]:
        m = re.match(r'OBS2_CASE name=(\S+) shape=(\S+) P="([^"]*)" digits_source="([^"]*)" divisor="([^"]*)" fix=(.*?) '
                     r'brief_expects="([^"]*)" nonzero_digit_count=(\d+) digits_equal_to_minus_one=(\d+) v=0x([0-9a-f]+) '
                     r'v_minus_2\^64=0x([0-9a-f]+)', c)
        assert m, c[:300]
        d = dict(name=m[1], shape=m[2], P=m[3], source=m[4], divisor=m[5], fix=(m[6] != 'none'), brief=m[7],
                 nonzero=int(m[8]), minus_ones=int(m[9]), v=int(m[10], 16), v_minus=int(m[11], 16))
        lst = re.findall(r'OBS2_DIGITS name=\S+ nonzero_index:hex=\[([0-9a-f:,]*)\]', c)[0]
        digits = [0] * N
        for item in filter(None, lst.split(',')):
            i, h = item.split(':'); digits[int(i)] = int(h, 16)
        d['digits'] = digits
        d['nz'] = [(i, x) for i, x in enumerate(digits) if x]
        assert len(d['nz']) == d['nonzero'] and sum(x == MINUS_ONE for x in digits) == d['minus_ones'], d['name']
        v = sum(x << i for i, x in enumerate(digits)) % FIELD
        assert v == d['v'] and (v - T64) % FIELD == d['v_minus'], d['name']
        lib = re.findall(r'OBS2_LIBRARY name=\S+ digit_sum=(\d+) max_digit=(\d+) top_nonzero_index=(\d+) integer_value=0x([0-9a-f]+)', c)
        if lib:
            d['lib'] = dict(digit_sum=int(lib[0][0]), max_digit=int(lib[0][1]), top=int(lib[0][2]), value=int(lib[0][3], 16))
            assert sum(digits) == d['lib']['digit_sum'] and max(digits) == d['lib']['max_digit'], d['name']
            assert sum(x << i for i, x in enumerate(digits)) == d['lib']['value'], d['name']
        d['panics'] = re.findall(r'OBS2_PANIC location=(\S+) message="([^\n]*)"', c)
        pv = re.findall(r'DIGIT_TEST P v=0x([0-9a-f]+)', c)
        pd = re.findall(r'DIGIT_TEST P committed_digits_hex_d0_first=\[([0-9a-f,]+)\]', c)
        d['prover_logged'] = bool(pv)
        if pv:   # the prover's own log of what it committed to must be these digits and this v
            assert [int(x, 16) for x in pd[0].split(',')] == digits and int(pv[0], 16) == v, d['name']
        for cc in re.findall(r'DIGIT_TEST [PV] circuit: fix_k=(\S+) zero_constraints=(\d+) v_pub=(\S+)', c):
            assert ((cc[0], cc[1]) == ('Some(65)', str(N - FIX))) if d['fix'] else ((cc[0], cc[1]) == ('None', '0')), d['name']
            assert cc[2] == 'none', d['name']
        r = re.findall(r'DIGIT_RESULT name=' + re.escape(d['name']) + r' built=(.*?) verify=(.*?) expected=(\S+) as_expected=(\S+)', c)
        assert len(r) == 1, d['name']
        d['built'], d['verify'], d['expected'], d['as_expected'] = r[0]
        d['outcome'] = ('ACCEPTED' if d['verify'].startswith('ACCEPTED') else 'REJECTED') if d['built'] == 'yes' else 'NOT BUILT'
        # per-kind arithmetic
        j = re.fullmatch(r'c[12]_(?:scalar|amount)_(?:literal|slots|slots_zero)_j(\d+)', d['name'])
        if j:
            j = int(j[1]); d['j'] = j
            assert d['nz'] == [(j, MINUS_ONE)] and d['v'] == (-(1 << j)) % FIELD, d['name']
            assert d['v_minus'] == (-(1 << j) - T64) % FIELD, d['name']
            assert (-(1 << j)) % ORDER == (ORDER - (1 << j)), d['name']      # the digits are a true discrete log of -2^j G
        j = re.fullmatch(r'c3_control_j(\d+)', d['name'])
        if j:
            assert d['lib']['value'] == ORDER - (1 << int(j[1])) and d['minus_ones'] == 0 and d['lib']['digit_sum'] == N, d['name']
        cases.append(d)
    return cases, builder

if __name__ == '__main__':
    run = pathlib.Path(sys.argv[1])
    for r in parse_table(run / 'table_check-stderr.log'):
        print(f"table: {r['name'][:10]:10s} order probable prime={r['prime']} k=1..{r['kmax']} hits log={r['hits']} python={len(r['py_hits'])} distinct x={r['distinct']}/{r['entries']}")
    cases, builder = parse_cases(run / 'cases-stderr.log')
    for b in builder:
        print('builder:', b[0], b[1][:110])
    for d in cases:
        loc = d['panics'][0][0] if d['panics'] else ''
        print(f"{d['name']:34s} fix={'yes' if d['fix'] else 'no ':3s} -1 digits={d['minus_ones']} nonzero={d['nonzero']:3d} {d['outcome']:9s} {d['built'][:44]:44s} {loc:32s} brief={d['brief'][:8]:8s} as_expected={d['as_expected']}")
    print('all arithmetic checks passed')
