# Independent arithmetic check of the hs logs. Usage: python3 -I check_hs_logs.py <stderr log>
import re, sys
log = open(sys.argv[1]).read()
pH = 0x7ffffffffffffffffffffffffffffffff735481d1969f317f9850b68df11df53  # order of Helios
pS = 2**255 - 19                                                          # order of Selene
claims = {"helios": (pH, pS), "selene": (pS, pH)}  # claim -> (p, q)
NB = 255
# the e vectors
E = {}
for m in re.finditer(r"HS_E_DIGITS side=(\w+) kind=(\w+) nonzero_index:decimal=\[([^\]]*)\]", log):
    e = [0] * NB
    for it in m.group(3).split(","):
        i, d = it.split(":"); e[int(i)] = int(d)
    E[(m.group(1), m.group(2))] = e
for (side, kind), e in E.items():
    p, q = claims[side]
    val = sum(d << i for i, d in enumerate(e))
    print(f"E {side} {kind}: value==p {val == p}  digit_sum={sum(e)}  e_100={e[100]}")
cases = {}
for m in re.finditer(r"HS_CASE name=(\S+) claim=(\w+) j=(\d+) .*?fix=(.*?) +divisor=.*?nonzero_digit_count=(\d+) digits_equal_to_minus_one=(\d+) v=0x([0-9a-f]+)", log):
    cases[m.group(1)] = m.groups()
for m in re.finditer(r"HS_DIGITS name=(\S+) nonzero_index:hex=\[([^\]]*)\]", log):
    name = m.group(1); _, side, j, fix, nz, nm1, vhex = cases[name]
    p, q = claims[side]; j = int(j)
    d = {}
    for it in m.group(2).split(","):
        i, h = it.split(":"); d[int(i)] = int(h, 16)
    v = sum(x << i for i, x in d.items()) % q
    ok_v = (v == int(vhex, 16))
    # expected v: (p - 2^j) mod q for the mp cases, (q - 2^j) mod q for D=1
    exp = (p - 2**j) % q if "_mp_" in name else (q - 2**j) % q
    hi = sum(1 for i in d if i >= 65)
    print(f"{name}: nonzero={len(d)} minus_one_digits={sum(1 for x in d.values() if x == q-1)} idx>=65_nonzero={hi} v_matches_log={ok_v} v==expected={v == exp} ({'(p-2^j) mod q' if '_mp_' in name else '(q-2^j) mod q'}) v_is_p_minus_2^j_as_integer={v == p - 2**j}")
