# Independent arithmetic check of a digit-tests log (pure Python integers; runs no upstream code).
import re, sys
q = 2**252 + 27742317777372353535851937790883648493
p = 2**255 - 19
N, K = 253, 244
log = open(sys.argv[1], errors='replace').read()
def one(pat):
    m = re.findall(pat, log); assert len(m) == 1, (pat, len(m)); return m[0]
assert int(one(r'DIGIT_PARAM q=0x([0-9a-f]+)'), 16) == q
assert int(one(r'DIGIT_PARAM p=0x([0-9a-f]+)'), 16) == p
assert int(one(r'DIGIT_PARAM NUM_BITS=(\d+)')) == N and int(one(r'DIGIT_PARAM K=(\d+)')) == K
assert N * 2**(K-1) < q / 2 and 2 * N * 2**(K-1) < q and not (N * 2**K * 2 < q)
x = int(one(r'DIGIT_VALUE x=0x([0-9a-f]+)'), 16)
assert N < x < 2**(K-1)
vec = lambda s: [int(d, 16) for d in s.split(',')]
val = lambda d: sum(di << i for i, di in enumerate(d))
honest = vec(one(r'DIGIT_VALUE honest_digits_hex_d0_first=\[([0-9a-f,]+)\]'))
mal = vec(one(r'DIGIT_VALUE test1_digits_hex_d0_first=\[([0-9a-f,]+)\]'))
for d in (honest, mal):
    assert len(d) == N and sum(d) == N and all(di >= 0 for di in d)
assert val(honest) == x and all(di == 0 for di in honest[K:])
assert val(mal) == x + q and val(mal) % q == x and any(di != 0 for di in mal[K:])
print('x            =', hex(x))
print('honest digits: integer value == x, digit sum 253, top index', max(i for i, di in enumerate(honest) if di), ', max digit', max(honest))
print('test1 digits : integer value == x + q exactly, digit sum 253, top index', max(i for i, di in enumerate(mal) if di), ', max digit', max(mal))
print('(x + q) mod p=', hex((x + q) % p), ' != x:', (x + q) % p != x)
# Per case: the prover's committed digits and v
cases = re.split(r'DIGIT_CASE begin name=', log)[1:]
half, quarter = pow(2, -1, p), pow(4, -1, p)
for c in cases:
    name = c.split()[0]
    v = re.findall(r'DIGIT_TEST P v=0x([0-9a-f]+)', c)
    d = re.findall(r'DIGIT_TEST P committed_digits_hex_d0_first=\[([0-9a-f,]+)\]', c)
    c = c.split('DIGIT_SUMMARY begin')[0]
    res = re.findall(r'DIGIT_RESULT name=' + re.escape(name) + r' built=(.*?) verify=(\S+)', c)
    assert len(v) == 1 and len(d) == 1 and len(res) == 1, name
    v = int(v[0], 16); d = vec(d[0])
    assert val(d) % p == v, name
    if 'fractional' in name:
        exp = list(honest); exp[0] = (exp[0] + half) % p; exp[1] = (exp[1] - quarter) % p
        kind = 'honest with d0+1/2, d1-1/4 (field)'; assert d == exp and v == x
    elif 'malleated' in name:
        kind = 'x+q digits'; assert d == mal and v == (x + q) % p and v != x
    else:
        kind = 'honest'; assert d == honest and v == x
    print(f'{name:36s} committed={kind:36s} v={"x" if v == x else "x+q" if v == (x+q) % p else "?"}  built={res[0][0]}  verify={res[0][1]}')
print('all arithmetic checks passed')
