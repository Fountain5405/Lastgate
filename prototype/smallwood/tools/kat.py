"""Known-answer vectors for the D1 protocol (spec 1.5, 1.6, 3.2, 4.1, 4.3, Appendix C items 1-5, 8,
and a full DECS commit and opening from fixed inputs; Appendix C items 10 and 11 are not here).

Written from the spec text only; Python standard library only.
Run: python3 -I tools/kat.py   Output: one `name value` per line.
"""
import hashlib

P = 2**31 - 2**24 + 1
LAMS = (128, 100)


def eta_of(lam):
    return 5 if lam == 128 else 4


def dlen(lam):
    return lam // 4


def pfx(lam):
    return b"M2P-D1-v1" + bytes([0x80 if lam == 128 else 0x64])


def H(lam, tag, data):
    return hashlib.shake_256(pfx(lam) + bytes([tag]) + data).digest(dlen(lam))


def XOF(lam, tag, data, n):
    return hashlib.shake_256(pfx(lam) + bytes([tag]) + data).digest(n)


def u32(i):
    return i.to_bytes(4, "little")


def ser_f(x):
    assert 0 <= x < P
    return u32(x)


def ser_k(c):
    return b"".join(ser_f(x) for x in c)


def de_f(b):
    if len(b) != 4:
        return None
    x = int.from_bytes(b, "little")
    return x if x < P else None


# ---- extension fields: coordinates in basis X^i, coordinate 0 first ----
REL = {5: [1, 0, -1, 0, 0], 4: [3, 0, 0, 0]}  # X^d = sum REL[i] X^i


def kmul(a, b, d):
    t = [0] * (2 * d - 1)
    for i in range(d):
        for j in range(d):
            t[i + j] += a[i] * b[j]
    for k in range(2 * d - 2, d - 1, -1):
        c = t[k]
        t[k] = 0
        for i in range(d):
            t[k - d + i] += c * REL[d][i]
    return [x % P for x in t[:d]]


def kpow(a, e, d):
    r = [1] + [0] * (d - 1)
    while e:
        if e & 1:
            r = kmul(r, a, d)
        a = kmul(a, a, d)
        e >>= 1
    return r


def kinv(a, d):
    return kpow(a, P**d - 2, d)


# ---- sampling (4.3) ----
def words_to_bytes(ws):
    return b"".join(u32(w) for w in ws)


def sample_f(stream, pos):
    while True:
        x = int.from_bytes(stream[pos:pos + 4], "little") & 0x7FFFFFFF
        pos += 4
        if x < P:
            return x, pos


def sample_k(stream, pos, d):
    c = []
    for _ in range(d):
        x, pos = sample_f(stream, pos)
        c.append(x)
    return c, pos


def sample_not_123(stream, pos, d):
    while True:
        c, pos = sample_k(stream, pos, d)
        if not (c[1:] == [0] * (d - 1) and c[0] in (1, 2, 3)):
            return c, pos


def sample_set(stream, n_leaves, count):
    s, pos, draws = set(), 0, 0
    while len(s) < count:
        j = int.from_bytes(stream[pos:pos + 4], "little") & (n_leaves - 1)
        pos += 4
        draws += 1
        s.add(j)
    return sorted(s), draws


def hx(b):
    return b.hex()


def out(name, val):
    print(name, val)


def csv(c):
    return ",".join(str(x) for x in c)


# ---- evaluation points (1.5) ----
def g(k):
    return pow(3, (P - 1) // 2**k, P)


def scan(log_n, e):
    """Spec 3.1 scan: returns the emitted (level, index) positions in order."""
    known, emitted = sorted(e), []
    for l in range(log_n):
        nxt, i = [], 0
        while i < len(known):
            x = known[i]
            if x % 2 == 0 and i + 1 < len(known) and known[i + 1] == x + 1:
                i += 2
            else:
                emitted.append((l, x ^ 1))
                i += 1
            nxt.append(x >> 1)
        known = nxt
    return emitted


def merkle_root(lam, leaves):
    lvl = leaves
    while len(lvl) > 1:
        lvl = [H(lam, 0x01, lvl[i] + lvl[i + 1]) for i in range(0, len(lvl), 2)]
    return lvl[0]


def item67(big):
    # item 6 (tree part): leaves u_j = H(LEAF, one byte j), j = 0..15
    for lam in LAMS:
        u = [H(lam, 0x00, bytes([j])) for j in range(16)]
        out(f"merkle{lam}.leaf.0", hx(u[0]))
        out(f"merkle{lam}.node.u0u1", hx(H(lam, 0x01, u[0] + u[1])))
        out(f"merkle{lam}.root16", hx(merkle_root(lam, u)))
    # item 7
    em = scan(4, [5, 6, 12])
    out("merkle.scan.16.5_6_12", ",".join(f"{l}:{x}" for l, x in em))
    out("merkle.count.16.5_6_12", len(em))
    em = scan(4, [6, 7])
    out("merkle.count.16.6_7", len(em))
    e, _ = sample_set(big, 4096, 26)
    out("merkle.count.4096.26.xof128", len(scan(12, e)))


def item69():
    # item 6 (leaf digest, spec 3.2 step 2). Inputs fixed here (the spec leaves them open):
    # j = 5, P+ values (1,2,3), Md values (4,5), tape = bytes 0,1,2,... of length T.
    # item 9 (h_R, spec 3.2 step 5): eta_decs = 2, degree bound 3,
    # R_0 = 1+2X+3X^2+4X^3, R_1 = 5+6X+7X^2+8X^3.
    for lam in LAMS:
        tape = bytes(range(16 if lam == 128 else 13))
        data = b"".join(ser_f(x) for x in (1, 2, 3, 4, 5)) + u32(5) + tape
        out(f"decs{lam}.leaf.j5", hx(H(lam, 0x00, data)))
        coeffs = b"".join(ser_f(x) for x in (1, 2, 3, 4, 5, 6, 7, 8))
        out(f"decs{lam}.hr.2x4", hx(H(lam, 0x02, coeffs)))


def tree_levels(lam, leaves):
    lv = [leaves]
    while len(lv[-1]) > 1:
        c = lv[-1]
        lv.append([H(lam, 0x01, c[i] + c[i + 1]) for i in range(0, len(c), 2)])
    return lv


def horner(c, x):
    r = 0
    for a in reversed(c):
        r = (r * x + a) % P
    return r


def itemdecs():
    """Full DECS (spec 3.2) from fixed inputs: N = 16, s = 3, s' = 3, eta_decs = 2, one data row
    (n = 1, so n_tot = 1 + 2*eta rows), degree bound d = 5, E = {0, 2, 5}, hence S = {1, 3, 4}.
    Prover randomness is the word stream w_k = (k * 0x9E3779B1 + 12345) mod 2^32: first the
    coefficients of Md_0, Md_1 (rejection sampling as in 4.3), then T bytes per leaf, four words
    per leaf, each word little-endian, truncated to T bytes. Rows: P+_i[j] = (i+1)*(j+2)*12345 + i*j.
    Gamma[k][i] = 1000*k + 17*i + 5 (row k is Md_k's row, i the row index)."""
    n_leaves, s, sp, ed, d1 = 16, 3, 3, 2, 6
    e = [0, 2, 5]
    for lam in LAMS:
        eta = eta_of(lam)
        nt = 1 + 2 * eta
        stream = words_to_bytes([(k * 0x9E3779B1 + 12345) & 0xFFFFFFFF for k in range(400)])
        pos, md = 0, []
        for _ in range(ed):
            row = []
            for _ in range(d1):
                x, pos = sample_f(stream, pos)
                row.append(x)
            md.append(row)
        tl = 16 if lam == 128 else 13
        tapes = []
        for _ in range(n_leaves):
            tapes.append(stream[pos:pos + 16][:tl])
            pos += 16
        rows = [[((i + 1) * (j + 2) * 12345 + i * j) % P for j in range(d1)] for i in range(nt)]
        pts = [pow(g(4), j, P) for j in range(n_leaves)]
        pv = [[horner(r, pts[j]) for r in rows] for j in range(n_leaves)]
        mv = [[horner(m, pts[j]) for m in md] for j in range(n_leaves)]
        leaves = [H(lam, 0x00, b"".join(ser_f(x) for x in pv[j] + mv[j]) + u32(j) + tapes[j])
                  for j in range(n_leaves)]
        lv = tree_levels(lam, leaves)
        gam = [[(1000 * k + 17 * i + 5) % P for i in range(nt)] for k in range(ed)]
        rs = []
        for k in range(ed):
            r = list(md[k])
            for i in range(nt):
                for j in range(d1):
                    r[j] = (r[j] + gam[k][i] * rows[i][j]) % P
            rs.append(r)
        hr = H(lam, 0x02, b"".join(ser_f(x) for r in rs for x in r))
        sset = [j for j in range(n_leaves) if j not in e][:s]
        assert sset == [1, 3, 4]
        sibs = [lv[l][x] for l, x in scan(4, e)]
        pre = f"decsfull{lam}"
        out(pre + ".root", hx(lv[-1][0]))
        out(pre + ".hr", hx(hr))
        out(pre + ".md_at_e", csv([mv[j][k] for j in e for k in range(ed)]))
        out(pre + ".r_at_s", csv([horner(rs[k], pts[j]) for j in sset for k in range(ed)]))
        out(pre + ".tapes", ",".join(hx(tapes[j]) for j in e))
        out(pre + ".sibs", ",".join(hx(x) for x in sibs))


def main():
    # item 1: hashes
    for lam in LAMS:
        for nm, tag in (("leaf", 0x00), ("node", 0x01), ("rpoly", 0x02),
                        ("fs_init", 0x10), ("fs_absorb", 0x11), ("fs_chal", 0x12)):
            out(f"H{lam}.{nm}.abc", hx(H(lam, tag, b"abc")))
    out("H128.0x00.abc", hx(H(128, 0x00, b"abc")))
    out("H100.0x02.empty", hx(H(100, 0x02, b"")))
    xin = bytes(32) + b"\x26"
    for lam in LAMS:
        out(f"XOF{lam}.0x12.zeros32_0x26.64", hx(XOF(lam, 0x12, xin, 64)))

    # item 2: serialization
    out("ser_f.0x12345678", hx(ser_f(0x12345678)))
    k5 = [1, 2, 3, 4, 5]
    k4 = [1, 2, 3, 4]
    out("ser_k5.1..5", hx(ser_k(k5)))
    out("ser_k4.1..4", hx(ser_k(k4)))
    out("de_f.p", de_f(u32(P)))
    out("de_f.p_minus_1", de_f(u32(P - 1)))
    out("de_f.ffffffff", de_f(u32(0xFFFFFFFF)))

    # item 3: products and inverses
    a5, b5 = [1, 2, 3, 4, 5], [P - 1, 7, 0, 11, P - 2]
    a4, b4 = [1, 2, 3, 4], [P - 1, 7, 0, 11]
    out("k5.a", csv(a5)); out("k5.b", csv(b5))
    out("k5.a*b", csv(kmul(a5, b5, 5)))
    out("k5.inv(a)", csv(kinv(a5, 5)))
    out("k4.a", csv(a4)); out("k4.b", csv(b4))
    out("k4.a*b", csv(kmul(a4, b4, 4)))
    out("k4.inv(a)", csv(kinv(a4, 4)))
    assert kmul(a5, kinv(a5, 5), 5) == [1, 0, 0, 0, 0]
    assert kmul(a4, kinv(a4, 4), 4) == [1, 0, 0, 0]

    # item 4: sampling
    f_words = [1, 0x7F000001, 0x80000002, 0xFFFFFFFF, 0x7F000000, 4, 5, 6, 7, 8, 9]
    fs = words_to_bytes(f_words)
    pos, res = 0, []
    for _ in range(8):
        x, pos = sample_f(fs, pos)
        res.append(x)
    out("sample.f8.raw_with_rejects", csv(res))
    big = XOF(128, 0x12, xin, 4096)
    pos, res = 0, []
    for _ in range(8):
        x, pos = sample_f(big, pos)
        res.append(x)
    out("sample.f8.xof128", csv(res))
    for d in (5, 4):
        lam = 128 if d == 5 else 100
        st = XOF(lam, 0x12, xin, 4096)
        pos = 0
        for i in range(3):
            c, pos = sample_k(st, pos, d)
            out(f"sample.k{d}.xof.{i}", csv(c))
        rl = words_to_bytes([2] + [0] * (d - 1) + [1] + [0] * (d - 1) + [3] + [0] * (d - 1)
                            + [9, 8, 7, 6, 5][:d])
        c, _ = sample_not_123(rl, 0, d)
        out(f"sample.rlin{d}.raw_2_1_3_then_9876", csv(c))
    # r_lin: first coordinate 1, 2 or 3 with a nonzero higher coordinate is NOT rejected
    for d in (5, 4):
        for c0, at in ((1, 1), (2, 2), (3, d - 1)):
            v = [c0] + [0] * (d - 1)
            v[at] = 9
            c, _ = sample_not_123(words_to_bytes(v + [5] * d), 0, d)
            assert c == v
            out(f"sample.rlin{d}.first{c0}_higher_nonzero", csv(c))
    # E sets
    out("sample.E.1024.2.raw", csv(sample_set(words_to_bytes([5, 5 + 1024, 700, 9]), 1024, 2)[0]))
    ws = [(i * 0x9E3779B1 + 12345) & 0xFFFFFFFF for i in range(40)]
    ws[5] = ws[2]
    e, draws = sample_set(words_to_bytes(ws), 4096, 26)
    assert draws > 26
    out("sample.E.4096.26.raw_with_repeat", csv(e))
    e, _ = sample_set(big, 4096, 26)
    out("sample.E.4096.26.xof128", csv(e))

    # item 5: transcript
    # (lambda, N, s, s', eta_decs, omega, ell, tau', n, m_lcs)
    # The lambda 100 row uses eta_decs 24 and s' 26 (the lambda 128 values), a set the verifier
    # rejects; the transcript does not care, and the vector pins the byte layout only.
    sets = {128: (4096, 61, 26, 24, 14750, 14, 66, 248, 58),
            100: (4096, 61, 26, 24, 14750, 14, 66, 247, 58)}
    pub = b"".join(ser_f(i) for i in range(52))
    data11 = bytes([0x11]) * 32
    for lam in LAMS:
        n_, s, sp, ed, om, ell, tp, n, m = sets[lam]
        init = (u32(lam) + u32(eta_of(lam)) + u32(n_) + u32(s) + u32(sp) + u32(ed) + u32(om)
                + u32(ell) + u32(tp) + u32(n) + u32(m) + pub)
        ts = H(lam, 0x10, init)
        out(f"ts{lam}.init", hx(ts))
        for lab in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07):
            t2 = H(lam, 0x11, ts + bytes([lab]) + u32(len(data11)) + data11)
            out(f"ts{lam}.absorb.{lab:02x}", hx(t2))
            if lab == 0x01:
                t1 = t2
        out(f"ts{lam}.absorb.empty_0x01", hx(H(lam, 0x11, ts + b"\x01" + u32(0))))
        d = eta_of(lam)
        for lab in (0x21, 0x22, 0x23, 0x24, 0x25, 0x26):
            st = XOF(lam, 0x12, ts + bytes([lab]), 64)
            c, _ = sample_k(st, 0, d)
            out(f"chal{lam}.init.{lab:02x}.k0", csv(c))
            st = XOF(lam, 0x12, t1 + bytes([lab]), 64)
            c, _ = sample_k(st, 0, d)
            out(f"chal{lam}.after_root.{lab:02x}.k0", csv(c))

    # item 8: points
    for k in (10, 12, 14, 16):
        out(f"g{k}", hex(g(k)))
    out("e1.4096", hex(g(12)))
    out("c0", 3)
    out("c1", 3 * g(10) % P)
    out("c86", 3 * pow(g(10), 86, P) % P)

    item67(big)
    item69()
    itemdecs()


main()
