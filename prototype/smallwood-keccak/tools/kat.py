# Independent tower-field product from spec 1.1 (standard library only).
# T_{k+1} = T_k[X_k]/(X_k^2 + X_{k-1} X_k + 1), X_{-1} = 1.
# An element of T_k is a 2^k-bit integer: low half = coefficient of 1, high half = coefficient of X_{k-1}.
from hashlib import shake_256


def mul(k, a, b):
    if k == 0:
        return a & b
    h = 1 << (k - 1)
    m = (1 << h) - 1
    a0, a1, b0, b1 = a & m, a >> h, b & m, b >> h
    alpha = 1 if k == 1 else 1 << (1 << (k - 2))  # X_{k-2} as an element of T_{k-1}
    lo = mul(k - 1, a0, b0)
    hi = mul(k - 1, a1, b1)
    cross = mul(k - 1, a0, b1) ^ mul(k - 1, a1, b0)
    # X^2 = alpha X + 1
    return (lo ^ hi) | ((cross ^ mul(k - 1, alpha, hi)) << h)


T4 = [(0x48a8, 0xf8a4, 0x3656), (0xf8a4, 0xf8a4, 0xe7e6), (0x448b, 0x0585, 0x47d3),
      (0x0585, 0x0585, 0x8057), (0x0001, 0x6a57, 0x6a57), (0xf62c, 0x0dbd, 0xa9da),
      (0xf62c, 0xf62c, 0x37bb)]
for a, b, c in T4:
    assert mul(4, a, b) == c, (hex(a), hex(b), hex(mul(4, a, b)))

for i in range(8):
    d = shake_256(b"kat-kmul" + bytes([i])).digest(32)
    a = int.from_bytes(d[:16], "little")
    b = int.from_bytes(d[16:], "little")
    print(f"kmul.{i} {a:x} {b:x} {mul(7, a, b):x}")


# Hash, transcript and Merkle vectors from spec 1.6, 3.1, 4.1, 4.3 (SHAKE256 from the standard library).
def pfx(v):
    return b"M2P-D3a-v1" + bytes([v])


def xof(v, tag, data, n):
    return shake_256(pfx(v) + bytes([tag]) + data).digest(n)


def H(v, tag, data):
    return xof(v, tag, data, 32)


def u32(x):
    return x.to_bytes(4, "little")


TAGS = [0x00, 0x01, 0x02, 0x10, 0x11, 0x12]
for v in (1, 2):
    for t in TAGS:
        print(f"H.{v}.{t:02x}.abc {H(v, t, b'abc').hex()}")

# P1 = z-free, n 1, phi 12, N 2048, s 23; the 13 INIT words of 4.1; public of C.2.
WORDS = [1, 1, 12, 2048, 23, 25, 29, 4, 1312, 11, 196, 126, 4]
Y0 = bytes(32)
Y1 = b"".join(x.to_bytes(8, "little") for x in
              (0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D))
ts = H(1, 0x10, b"".join(u32(w) for w in WORDS) + Y0 + Y1)
print(f"init.state {ts.hex()}")


def absorb(v, ts, label, data):
    return H(v, 0x11, ts + bytes([label]) + u32(len(data)) + data)


ts = absorb(1, ts, 0x01, bytes([0x11]) * 32)
print(f"root.state {ts.hex()}")


def chal(label):
    return lambda n: xof(1, 0x12, ts + bytes([label]), n)


def ks(label, count):
    b = chal(label)(16 * count)
    return [int.from_bytes(b[16 * i:16 * i + 16], "little") for i in range(count)]


b = chal(0x21)(8)
print("gamma.i " + " ".join(f"{int.from_bytes(b[2 * i:2 * i + 2], 'little'):04x}" for i in range(4)))
print("outpt.k " + " ".join(f"{k:x}" for k in ks(0x22, 2)))
for c in (0, 5):
    k = int.from_bytes(xof(1, 0x12, ts + bytes([0x2D, c]), 16), "little")
    print(f"chalc.{c} {k:x}")
# r_lin, m = 12: consecutive K elements of CHAL(LIN_R) until one is not in {elem(1)..elem(12)}.
pool = ks(0x2A, 8)
print(f"linr.k {next(k for k in pool if not 1 <= k <= 12):x}")
# E: 4 bytes at a time, j = u32le AND (N - 1), add if new, until 25 elements; sorted.
stream, pos, E = chal(0x2C)(4096), 0, set()
while len(E) < 25:
    E.add(int.from_bytes(stream[pos:pos + 4], "little") & 2047)
    pos += 4
print("open.set " + ",".join(map(str, sorted(E))))


def node(l, x, leaves):
    if l == 0:
        return leaves[x]
    return H(1, 0x01, node(l - 1, 2 * x, leaves) + node(l - 1, 2 * x + 1, leaves))


leaves = [H(1, 0x00, u32(j)) for j in range(8)]
print(f"merkle.root8 {node(3, 0, leaves).hex()}")
known, sibs = [1, 2, 5], []
for l in range(3):
    nxt, i = [], 0
    while i < len(known):
        x = known[i]
        if x % 2 == 0 and i + 1 < len(known) and known[i + 1] == x + 1:
            i += 2
        else:
            sibs.append(node(l, x ^ 1, leaves).hex())
            i += 1
        nxt.append(x >> 1)
    known = nxt
print("merkle.path8 " + ",".join(sibs))


# DECS leaf digest and h_R (spec 3.2), z-free: leaf j = 5; R_0, R_1 with three coefficients each.
def ser(words):
    return b"".join(w.to_bytes(2, "little") for w in words)


leaf = H(1, 0x00, ser([1, 0x1234, 0xABCD]) + ser([0xFF, 0x8001]) + u32(5) + bytes(range(16)))
print(f"decs.leaf {leaf.hex()}")
print(f"decs.hr {H(1, 0x02, ser([1, 2, 3, 0x1000, 0xFFFF, 0])).hex()}")


# Tail challenges of the merge (spec 3.9): candidate r_i = first K of CHALC(MG_T, ctr), accepted by the
# rank predicate over F on chi_x(r_1..r_i) = prod_j (x_j r_j + (1 + x_j)(1 + r_j)), x_j = bit j-1 of x.
def chi(rs):
    v = [1]
    for r in rs:
        v = [mul(7, a, r ^ 1) for a in v] + [mul(7, a, r) for a in v]
    return v


def rank_f2(vs):
    basis, rank = {}, 0
    for x in vs:
        while x:
            h = x.bit_length() - 1
            if h not in basis:
                basis[h] = x
                rank += 1
                break
            x ^= basis[h]
    return rank


def accepted(prefix, c):
    i = len(prefix) + 1
    if i >= 8:
        return c != 1
    return rank_f2(chi(prefix + [c])) == (1 << i if i <= 6 else 128)


tts, prefix, ctrs = ts, [], []  # ts is still the state after ABSORB(ROOT)
for i in range(1, 9):
    tts = absorb(1, tts, 0x07, bytes([i]) * 32)
    for ctr in range(256):
        c = int.from_bytes(xof(1, 0x12, tts + bytes([0x2D, ctr]), 16), "little")
        if accepted(prefix, c):
            break
    else:
        raise SystemExit("no counter")
    prefix.append(c)
    ctrs.append(ctr)
    tts = absorb(1, tts, 0x0D, bytes([ctr]))
print("tail.ctr " + " ".join(map(str, ctrs)))
print(f"tail.r7 {prefix[6]:x}")

# A second INIT vector: z-committed, n 5, phi 8, N 2048 (s, s', eta_decs fixed from the search of 5.4),
# five instances with pairwise distinct y0 and y1 (lane = c * 0x9E3779B97F4A7C15 mod 2^64, c = 1 + k + 5 l + 20 a).
N5, PHI5, NL5, S5, SP5, ETA5 = 5, 8, 2048, 36, 28, 34
B5 = 1344 + 1600 * (PHI5 - 1) + 1344
OMEGA_I5 = N5 * B5 // 16 + 128
LSTAR5 = (OMEGA_I5 - 1).bit_length()
LZ5, D5 = 3 + 3, 24 // PHI5
TAU5 = 1 + D5 * (3 * (11 + LZ5) + 3 + 22) + 2 * (4 + LSTAR5) + 2 * LSTAR5
TAUP5 = TAU5 + D5 + 1
NROWS5 = -(-(OMEGA_I5 + 8 * TAUP5) // S5)
WORDS5 = [2, N5, PHI5, NL5, S5, SP5, ETA5, LZ5, OMEGA_I5, LSTAR5, TAUP5, NROWS5, 4]


def y(a, k):
    return b"".join(((1 + k + 5 * l + 20 * a) * 0x9E3779B97F4A7C15 % 2**64).to_bytes(8, "little") for l in range(4))


print("init2.y0 " + ",".join(y(0, k).hex() for k in range(N5)))
print("init2.y1 " + ",".join(y(1, k).hex() for k in range(N5)))
pub = b"".join(y(0, k) + y(1, k) for k in range(N5))
print(f"init2.state {H(2, 0x10, b''.join(u32(w) for w in WORDS5) + pub).hex()}")
