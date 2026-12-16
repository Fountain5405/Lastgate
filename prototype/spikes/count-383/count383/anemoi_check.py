"""Executable check of the Anemoi x^7 claim of levers.py. Run: python3 -m count383.anemoi_check

The claim checked: Anemoi x^7 over F_p (p = 2^383 - 187), t = 4 (l = 2 Flystels per round),
13 rounds at 128 bits, costs 5 rows per Flystel under D1's degree-3 row form and 2 under the
degree-7 row form, and with degree-7 rows the hash proof is 78,329 B at N = 65,536, 80 calls.
Write-up with results and labels: VERIFY-ANEMOI.md. Standard library only.

Reference (untrusted data, read through the GitHub API): the designers' Sage code,
anemoi-hash/anemoi-hash `anemoi.sage` at commit 3e86ff0cafa5 (the commit levers.py cites; the
newest on that repository). Test vectors: anemoi-hash/anemoi-rust at 647c921c38f5, whose tests
say "Generated from https://github.com/anemoi-hash/anemoi-hash/". This module re-implements the
Sage code in plain Python; the parts used are:

  constants:  PI_0, PI_1 (digits of pi); g = F.multiplicative_generator(); beta = g;
              delta = g^-1; QUAD = 2 (prime field); alpha_inv = alpha^-1 mod (p - 1);
              C[r][i] = g*(pi0^r)^2 + (pi0^r + pi1^i)^alpha,
              D[r][i] = g*(pi1^i)^2 + (pi0^r + pi1^i)^alpha + delta, pi0 = PI_0 mod p, ...
  rounds:     get_n_rounds(s, l, alpha): smallest r with binomial(4lr + kappa, 2lr)^2 >= 2^s,
              kappa = {3: 1, 5: 2, 7: 4, 9: 7, 11: 9}, then r + 2 + min(5, l + 1), at least 8.
  MDS (l=2):  get_mds: b = g, g^2, ... until M_2 gives an MDS matrix; M = [[1, b], [b, 1 + b^2]]
              (M_2 applied to unit vectors, transposed). det M = 1 and the entries are nonzero
              whenever b != 0 and b^2 != -1, so the first candidate b = g is taken.
  linear:     x <- M x; y <- M (y rotated left by one); then y += x; x += y (PHT).
  round:      x += C[r]; y += D[r]; linear layer; open Flystel on each pair (x_i, y_i):
              x -= beta*y^2; y -= x^(1/alpha); x += beta*y^2 + delta.
  final:      one more linear layer after the last round.
  modes:      sponge_hash (Hirose-style padding, sigma in the last capacity cell) and jive.

Layout (check 4), exactly as levers.py item 3. Spec = D1 protocol spec section 2.6: a row is
    aS^d + aQ*bQ - e = 0  with  aS = AS*w + cAS, aQ = AQ*w, bQ = BQ*w + cBQ, e = Em*w,
d = 3 in D1 (the degree-7 variant is levers.py's lever, argued there, not here). So aS and bQ
may carry a public constant; aQ and e are witness-only (no constant vector). Constants that
must sit in aQ or e are carried by one witness cell ONE (cell 0) fixed to 1 by a direct linear
constraint of the 2.7 kind (levers.py "Constants"; +1 cell per statement). Every slot may be
any linear combination of witness cells (2.5: inputs are affine forms; chaining is free).

Per Flystel, with inputs x, y (affine forms in earlier cells, round constants included) and
w = y - v, the reference's two verification equations are
    (a) w^alpha + beta*y^2 - x = 0        (b) w^alpha + beta*v^2 + delta - u = 0,
v = y - w is affine, so the new cells are w and u (and the chain cells below).
  degree 7, alpha 7 (2 rows, new cells w, u):
    (a) aS = w, aQ = beta*y, bQ = y, e = x
    (b) aS = w, aQ = beta*v, bQ = v, e = u - delta
  degree 3, alpha 7 (5 rows, new cells w, w3, w4, W, u; alpha 5 uses W = w4*w):
    1. aS = w,  aQ = 0,      bQ = 0,  e = w3            w^3 = w3
    2. aS = 0,  aQ = w3,     bQ = w,  e = w4            w3*w = w4
    3. aS = 0,  aQ = w4,     bQ = w3, e = W             w4*w3 = W
    4. aS = 0,  aQ = beta*y, bQ = y,  e = x - W         (a) with w^7 replaced by W
    5. aS = 0,  aQ = beta*v, bQ = v,  e = u - W - delta (b) likewise
  degree 3, alpha 3 (2 rows): (a) and (b) of the degree-7 form with d = 3.
In aQ and e every constant (round constants inside x, y, v; delta) is moved onto ONE.

Soundness of the layout (check 4c), argued, then tested by perturbation. Fix the cells that
precede a Flystel (so x, y are fixed field elements) and ONE = 1.
  degree 7: row (a) says w^7 = x - beta*y^2. Since gcd(7, p - 1) = 1 (check 1), z -> z^7 is a
    bijection of F_p, so w = (x - beta*y^2)^(1/7) is the only solution; v = y - w is then
    fixed; row (b) gives u = w^7 + beta*v^2 + delta, unique. So (w, u) is a function of the
    inputs and equals the open Flystel's output (u, v) by the reference's own derivation.
  degree 3: rows 1-3 force w3 = w^3, w4 = w^4, W = w^7 (W = w^5 for alpha 5); row 4 forces
    W = x - beta*y^2, so w^alpha = x - beta*y^2 and w is unique as above; then w3, w4, W are
    fixed by rows 1-3 and u by row 5.
  By induction over Flystels in evaluation order (each Flystel's x, y are affine in cells of
  earlier rounds and the permutation inputs), every cell of a permutation is a function of
  its inputs and ONE, and the permutation output (affine in the last round's cells) is the
  Anemoi output. So the rows hold if and only if the trace is the honest one: no single- or
  multi-cell change survives. The test perturbs each cell of an honest trace (ONE and the
  inputs included) by several nonzero amounts and checks that some row, or ONE's linear
  constraint, fails; that is the executable part of the argument, not a proof of it.

What this module does NOT verify: the degree-7 row form's soundness inside D1 (tau', the
sum-check and product split of levers.py item 1; a separate write-up), Anemoi's cryptanalytic
security (the round rule is the designers'), and that 5 rows per Flystel is minimal at degree 3.
"""
import random
from math import comb, gcd

from count383 import levers
from count383.report import SHAPE_383
from count383.size import P383, Q383, Stmt
from count383.stmt import ROUND_COUNTS, overhead

REF_SAGE = "anemoi-hash/anemoi-hash anemoi.sage @ 3e86ff0cafa5"
REF_RUST = "anemoi-hash/anemoi-rust @ 647c921c38f5"

PI_0 = 1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679
PI_1 = 8214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196
KAPPA = {3: 1, 5: 2, 7: 4, 9: 7, 11: 9}

# Fields of the reference vectors (anemoi-hash constants.py at 3e86ff0cafa5).
BLS12_381_BASE = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
BLS12_377_SCALAR = 0x12ab655e9a2ca55660b44d1e5c37b00159aa76fed00000010a11800000000001


# ---------------------------------------------------------------- check 1: field conditions

def is_probable_prime(n):
    """Miller-Rabin with the first 16 prime bases: a proof for n < 3.3e24 (the first 12 bases
    already suffice there), a probable-prime test above it."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# Factorizations of p - 1, found with trial division, Pollard rho and (one factor of p383) ECM in
# a scratch run; factor_status() re-checks the product and each factor's primality. Factors
# above 3.3e24 are probable primes (Miller-Rabin, 16 bases), so "g is a generator" holds up to
# that. "composite" is a leftover known to be composite (it fails Miller-Rabin) whose prime
# factors were not found (only the BLS12-381 vector field, where g is not needed: the Rust
# vectors give beta = 2 and the check only shows that 2 passes every known factor).
PM1 = {
    "p383": {"primes": [2, 2, 3, 5, 10211, 575131529129, 1631235845567066729,  # last two: rho, ECM
                        34275585315876169535825731013955432020686980960977076060073381689104960386232837],
             "composite": 1},
    "q383": {"primes": [2, 53, 21391, 683489, 65314602877,
                        194629903015625546971737692610552428548723205207106032874727847809214217163120607712498933449],
             "composite": 1},
    "bls12_377_scalar": {"primes": [2] * 47 + [3, 5, 7, 13, 499, 958612291309063373,
                                               9586122913090633729, 9586122913090633729],
                         "composite": 1},
    "bls12_381_base": {"primes": [2, 3, 3, 11, 23, 47, 10177, 859267, 52437899],
                       "composite": 40779082677007683858387704352100373424202419568321202182099051180646389843921455564157920767},
}
FIELD_P = {"p383": P383, "q383": Q383, "bls12_377_scalar": BLS12_377_SCALAR,
           "bls12_381_base": BLS12_381_BASE}


def factor_status(name):
    """Re-check a stored factorization: product, primality of each prime, compositeness of the
    leftover. Returns (complete, distinct primes)."""
    p, f = FIELD_P[name], PM1[name]
    prod = f["composite"]
    for q in f["primes"]:
        prod *= q
    assert prod == p - 1, name
    assert all(is_probable_prime(q) for q in f["primes"]), name
    if f["composite"] != 1:
        assert not is_probable_prime(f["composite"]), name
    return f["composite"] == 1, sorted(set(f["primes"]))


def smallest_alpha(p):
    """The reference's default alpha for a prime field: smallest a >= 3 with gcd(a, p-1) = 1."""
    a = 3
    while gcd(a, p - 1) != 1:
        a += 1
    return a


def generator_candidate(p, primes):
    """Smallest g >= 2 with g^((p-1)/q) != 1 for every known prime q | p-1. With a complete
    factorization this is the smallest primitive root, which is what the reference's Sage
    multiplicative_generator() returns for the fields the Rust vectors cover (tested)."""
    g = 2
    while any(pow(g, (p - 1) // q, p) == 1 for q in primes):
        g += 1
    return g


def field_conditions(name, alpha, l=2):
    p = FIELD_P[name]
    complete, primes = factor_status(name)
    g = generator_candidate(p, primes)
    b = g  # get_mds's first candidate for l = 2
    mds = [[1, b % p], [b % p, (1 + b * b) % p]]
    return dict(
        field=name, alpha=alpha, gcd_alpha=gcd(alpha, p - 1), smallest_alpha=smallest_alpha(p),
        alpha_inv=pow(alpha, -1, p - 1), alpha_inv_ok=alpha * pow(alpha, -1, p - 1) % (p - 1) == 1,
        factorization_complete=complete, g=g, g_is_smallest_generator=complete,
        delta=pow(g, -1, p), mds_entries_nonzero=all(v != 0 for r in mds for v in r),
        mds_det=(mds[0][0] * mds[1][1] - mds[0][1] * mds[1][0]) % p,
        capacity_bits_ok_128=p.bit_length() >= 2 * 128 - 3,
        capacity_bits_ok_192=p.bit_length() >= 2 * 192 - 3)


# ---------------------------------------------------------------- check 3: round count

def n_rounds(s, l, alpha):
    """get_n_rounds of the reference, verbatim in integers."""
    r, complexity = 0, 0
    while complexity < 2 ** s:
        r += 1
        complexity = comb(4 * l * r + KAPPA[alpha], 2 * l * r) ** 2
    return max(8, r + 2 + min(5, l + 1))


# ---------------------------------------------------------------- check 2: the permutation

class Anemoi:
    """AnemoiPermutation of the reference over a prime field, l = n_cols in {1, 2}."""

    def __init__(self, p, l, alpha, rounds=None, g=None, s=128):
        if l not in (1, 2):
            raise ValueError("only l = 1, 2 (t = 2, 4) are implemented")
        if gcd(alpha, p - 1) != 1:
            raise ValueError("alpha should be co-prime with p - 1")
        self.p, self.l, self.alpha = p, l, alpha
        self.alpha_inv = pow(alpha, -1, p - 1)
        self.rounds = n_rounds(s, l, alpha) if rounds is None else rounds
        self.g = g
        self.beta, self.delta = g % p, pow(g, -1, p)
        pi0, pi1 = PI_0 % p, PI_1 % p
        self.C, self.D = [], []
        for r in range(self.rounds):
            pr = pow(pi0, r, p)
            self.C.append([])
            self.D.append([])
            for i in range(l):
                pi = pow(pi1, i, p)
                pa = pow(pr + pi, alpha, p)
                self.C[r].append((g * pr * pr + pa) % p)
                self.D[r].append((g * pi * pi + pa + self.delta) % p)
        if l == 2:
            b = g % p
            assert b != 0 and (1 + b * b) % p != 0  # MDS for the first candidate (docstring)
            self.M = [[1, b], [b, (1 + b * b) % p]]
        else:
            self.M = [[1]]

    def mat(self, v):
        p = self.p
        return [sum(self.M[i][j] * v[j] for j in range(self.l)) % p for i in range(self.l)]

    def linear(self, x, y):
        p = self.p
        x = self.mat(x)
        y = self.mat(y[1:] + y[:1])
        y = [(y[i] + x[i]) % p for i in range(self.l)]
        x = [(x[i] + y[i]) % p for i in range(self.l)]
        return x, y

    def flystel(self, x, y):
        p = self.p
        x = (x - self.beta * y * y) % p
        y = (y - pow(x, self.alpha_inv, p)) % p
        x = (x + self.beta * y * y + self.delta) % p
        return x, y

    def permute(self, state):
        l, p = self.l, self.p
        x, y = list(state[:l]), list(state[l:])
        for r in range(self.rounds):
            x = [(x[i] + self.C[r][i]) % p for i in range(l)]
            y = [(y[i] + self.D[r][i]) % p for i in range(l)]
            x, y = self.linear(x, y)
            for i in range(l):
                x[i], y[i] = self.flystel(x[i], y[i])
        x, y = self.linear(x, y)
        return x + y

    def sbox_layer(self, state):
        l = self.l
        out = [self.flystel(state[i], state[l + i]) for i in range(l)]
        return [o[0] for o in out] + [o[1] for o in out]

    def sponge_hash(self, msg, r, h):
        """sponge_hash of the reference (the Rust hash_field agrees for non-empty input)."""
        t, p = 2 * self.l, self.p
        x = list(msg)
        if len(x) % r == 0 and len(x) != 0:
            sigma = 1
        else:
            sigma = 0
            x.append(1)
            x += [0] * (-len(x) % r)
        state = [0] * t
        blocks = [x[i:i + r] for i in range(0, len(x), r)]
        for k, blk in enumerate(blocks):
            for i in range(r):
                state[i] = (state[i] + blk[i]) % p
            state = self.permute(state)
            if k == len(blocks) - 1:
                state[-1] = (state[-1] + sigma) % p
        digest, pos = [], 0
        while len(digest) < h:
            digest.append(state[pos])
            pos += 1
            if pos == r:
                pos, state = 0, self.permute(state)
        return digest

    def jive(self, state, b):
        u = self.permute(state)
        c = len(state) // b
        return [sum(state[i + c * j] + u[i + c * j] for j in range(b)) % self.p for i in range(c)]


def anemoi_383(alpha=7, s=128, field="p383"):
    """Anemoi over a 383-bit field as the reference would build it (g from generator_candidate;
    see field_conditions for whether g is proven a generator)."""
    _, primes = factor_status(field)
    p = FIELD_P[field]
    return Anemoi(p, 2, alpha, g=generator_candidate(p, primes), s=s)


# ---------------------------------------------------------------- check 4: the layout

class Aff:
    """Affine form sum(coef * w[cell]) + const over F_p (spec 2.5's "affine form")."""
    __slots__ = ("p", "terms", "const")

    def __init__(self, p, terms=None, const=0):
        self.p, self.terms, self.const = p, {k: v % p for k, v in (terms or {}).items() if v % p}, const % p

    def __add__(self, o):
        t = dict(self.terms)
        for k, v in o.terms.items():
            t[k] = (t.get(k, 0) + v) % self.p
        return Aff(self.p, t, self.const + o.const)

    def __sub__(self, o):
        return self + o.scale(-1)

    def scale(self, k):
        return Aff(self.p, {c: v * k for c, v in self.terms.items()}, self.const * k)

    def plus(self, k):
        return Aff(self.p, self.terms, self.const + k)

    def value(self, w):
        return (sum(v * w[c] for c, v in self.terms.items()) + self.const) % self.p

    def witness_only(self):
        """The same form with its constant moved onto the ONE cell (cell 0)."""
        t = dict(self.terms)
        if self.const:
            t[0] = (t.get(0, 0) + self.const) % self.p
        return Aff(self.p, t, 0)



class Trace:
    """Witness vector and constraint rows of D1's form (spec 2.6), degree `deg`."""

    def __init__(self, p, deg):
        self.p, self.deg = p, deg
        self.w, self.names, self.rows = [1], ["ONE"], []

    def cell(self, value, name):
        self.w.append(value % self.p)
        self.names.append(name)
        return Aff(self.p, {len(self.w) - 1: 1})

    def zero(self):
        return Aff(self.p)

    def row(self, aS, aQ, bQ, e, kind):
        """aS, bQ keep their constants (cAS, cBQ allowed); aQ, e are made witness-only."""
        self.rows.append((aS, aQ.witness_only(), bQ, e.witness_only(), kind))

    def row_value(self, r, w=None):
        w = self.w if w is None else w
        aS, aQ, bQ, e, _ = r
        return (pow(aS.value(w), self.deg, self.p) + aQ.value(w) * bQ.value(w) - e.value(w)) % self.p

    def satisfied(self, w=None):
        w = self.w if w is None else w
        return w[0] == 1 and all(self.row_value(r, w) == 0 for r in self.rows)


def row_form_ok(row):
    """Spec 2.6: aQ = AQ*w and e = Em*w carry no constant; aS and bQ may."""
    aS, aQ, bQ, e, _ = row
    return aQ.const == 0 and e.const == 0


def flystel_rows(tr, A, x, y, tag):
    """Lay out one open Flystel on affine inputs (x, y); return the output forms (u, v)."""
    p, beta, delta, alpha = A.p, A.beta, A.delta, A.alpha
    xv, yv = x.value(tr.w), y.value(tr.w)
    wv = pow((xv - beta * yv * yv) % p, A.alpha_inv, p)
    vv = (yv - wv) % p
    uv = (pow(wv, alpha, p) + beta * vv * vv + delta) % p
    if (tr.deg, alpha) in ((7, 7), (3, 3)):
        w = tr.cell(wv, f"w{tag}")
        v = y - w
        u = tr.cell(uv, f"u{tag}")
        tr.row(w, y.scale(beta), y, x, "flystel-a")
        tr.row(w, v.scale(beta), v, u.plus(-delta), "flystel-b")
        return u, v
    if tr.deg == 3 and alpha in (5, 7):
        w = tr.cell(wv, f"w{tag}")
        w3 = tr.cell(pow(wv, 3, p), f"w3{tag}")
        w4 = tr.cell(pow(wv, 4, p), f"w4{tag}")
        W = tr.cell(pow(wv, alpha, p), f"W{tag}")
        v = y - w
        u = tr.cell(uv, f"u{tag}")
        z = tr.zero()
        tr.row(w, z, z, w3, "cube")
        tr.row(z, w3, w, w4, "w4")
        tr.row(z, w4, w if alpha == 5 else w3, W, "W")
        tr.row(z, y.scale(beta), y, x - W, "flystel-a")
        tr.row(z, v.scale(beta), v, (u - W).plus(-delta), "flystel-b")
        return u, v
    raise ValueError(f"no layout for alpha {alpha} at degree {tr.deg}")


def lin_aff(A, x, y):
    """The linear layer on affine forms (same arithmetic as Anemoi.linear)."""
    def mat(v):
        out = []
        for i in range(A.l):
            acc = Aff(A.p)
            for j in range(A.l):
                acc = acc + v[j].scale(A.M[i][j])
            out.append(acc)
        return out
    x = mat(x)
    y = mat(y[1:] + y[:1])
    y = [y[i] + x[i] for i in range(A.l)]
    x = [x[i] + y[i] for i in range(A.l)]
    return x, y


def layout_permutation(tr, A, inputs, call=0):
    """Rows and cells of one permutation on affine inputs; returns the output forms."""
    l = A.l
    x, y = list(inputs[:l]), list(inputs[l:])
    for r in range(A.rounds):
        x = [x[i].plus(A.C[r][i]) for i in range(l)]
        y = [y[i].plus(A.D[r][i]) for i in range(l)]
        x, y = lin_aff(A, x, y)
        for i in range(l):
            x[i], y[i] = flystel_rows(tr, A, x[i], y[i], f"[c{call},r{r},i{i}]")
    x, y = lin_aff(A, x, y)
    return x + y


def one_permutation(A, deg, state):
    """Trace of a single permutation whose inputs are free witness cells."""
    tr = Trace(A.p, deg)
    ins = [tr.cell(v, f"in{i}") for i, v in enumerate(state)]
    outs = layout_permutation(tr, A, ins)
    return tr, ins, outs


def perturbation_check(tr, deltas=(1, -1, 2), seed=1):
    """Change each cell of a satisfying trace by each delta (and one random nonzero amount);
    return the list of (cell, delta) that left every row and ONE's constraint satisfied."""
    p = tr.p
    rnd = random.Random(seed)
    base = [(aS.value(tr.w), aQ.value(tr.w), bQ.value(tr.w), e.value(tr.w)) for aS, aQ, bQ, e, _ in tr.rows]
    survivors = []
    for c in range(len(tr.w)):
        for d in list(deltas) + [rnd.randrange(1, p)]:
            if c == 0:
                continue  # ONE's direct linear constraint w[0] = 1 fails for any d != 0
            broken = False
            for (aS, aQ, bQ, e, _), (s0, q0, b0, e0) in zip(tr.rows, base):
                s1 = (s0 + aS.terms.get(c, 0) * d) % p
                q1 = (q0 + aQ.terms.get(c, 0) * d) % p
                b1 = (b0 + bQ.terms.get(c, 0) * d) % p
                e1 = (e0 + e.terms.get(c, 0) * d) % p
                if (pow(s1, tr.deg, p) + q1 * b1 - e1) % p:
                    broken = True
                    break
            if not broken:
                survivors.append((c, d))
    return survivors


def layout_report(A, deg, state):
    tr, ins, outs = one_permutation(A, deg, state)
    new_cells = len(tr.w) - 1 - len(ins)
    return dict(rows=len(tr.rows), new_cells=new_cells, satisfied=tr.satisfied(),
                row_form_ok=all(row_form_ok(r) for r in tr.rows),
                output_matches=[o.value(tr.w) for o in outs] == A.permute(state),
                trace=tr)


# ---------------------------------------------------------------- check 5: statement mapping

def statement_calls(n_in=2, n_out=2, depth=32):
    """The hash uses of the 80-call statement (design note 6.1-6.4, 6.8): (name, message
    elements excluding the tag). Per input: P, mk, A, A_4, ok, rec, depth tree nodes, nf; per
    output: rec. le64(a) and le64(index) are one element each at 383 bits."""
    per_in = [("P", 1), ("mk", 1), ("A", 2), ("A6", 2), ("ok", 2), ("rec", 3)]
    per_in += [("node", 2)] * depth + [("nf", 3)]
    return per_in * n_in + [("rec_out", 3)] * n_out


def perms_for(m, t, tag_in_capacity=True):
    """Permutations for one fixed-length hash of m elements, capacity 1, rate t - 1.
    Tag in capacity: ceil(m / rate). Tag as a message element in the reference's sponge_hash
    (padding 1 0* unless the length is a multiple of the rate): length m + 1."""
    r = t - 1
    if tag_in_capacity:
        return -(-m // r)
    L = m + 1
    return L // r if L % r == 0 else -(-(L + 1) // r)


def total_perms(t, tag_in_capacity=True):
    return sum(perms_for(m, t, tag_in_capacity) for _, m in statement_calls())


def tagged_hash_chain(A, deg, seed=7):
    """rec = H(REC; ok, a, rho) then node = H(NODE; rec, sib): tags as constants in the
    capacity cell, the digest fed on as an affine form. Returns (trace, rows, outputs ok)."""
    rnd = random.Random(seed)
    p = A.p
    tr = Trace(p, deg)
    ok, a, rho, sib = (tr.cell(rnd.randrange(p), n) for n in ("ok", "a", "rho", "sib"))
    TAG_REC, TAG_NODE = 5, 9
    rec = layout_permutation(tr, A, [ok, a, rho, Aff(p, const=TAG_REC)], call=0)[0]
    node = layout_permutation(tr, A, [rec, sib, Aff(p), Aff(p, const=TAG_NODE)], call=1)[0]
    w = tr.w
    want_rec = A.permute([w[1], w[2], w[3], TAG_REC])[0]
    want_node = A.permute([want_rec, w[4], 0, TAG_NODE])[0]
    return tr, rec.value(w) == want_rec and node.value(w) == want_node


# ---------------------------------------------------------------- check 6: size

def size_from_counts(rows_per_perm, cells_per_perm, calls=80, N=65536, lam=128, deg=7):
    rows, cells = overhead(**SHAPE_383)
    st = Stmt(rows + calls * rows_per_perm, cells + calls * cells_per_perm + 1, levers.mmult_for(deg))
    r = levers.best_x(lam, N, levers.field_for("p"), st, deg=deg)
    return dict(rows=st.rows, omega=st.omega, s=r["s"], sp=r["sp"], expected=r["expected"],
                worst=r["worst"])


# ---------------------------------------------------------------- report

def main():
    print("check 1: field conditions")
    for name, a in (("p383", 7), ("q383", 7), ("q383", 3)):
        fc = field_conditions(name, a)
        print(f"  {name} alpha {a}: gcd {fc['gcd_alpha']}, reference default alpha "
              f"{fc['smallest_alpha']}, g {fc['g']} (smallest generator: {fc['g_is_smallest_generator']}), "
              f"MDS entries nonzero {fc['mds_entries_nonzero']}, det {fc['mds_det']}")
    print("check 3: round numbers (l = 2)")
    for s in (128, 192):
        for a in (3, 5, 7):
            print(f"  s {s} alpha {a}: rule {n_rounds(s, 2, a)}, ROUND_COUNTS "
                  f"{ROUND_COUNTS.get(('anemoi', 4, a, s))}")
    A = anemoi_383()
    state = [random.Random(3).randrange(A.p) for _ in range(4)]
    print("check 4: layout over F_p, alpha 7, 13 rounds")
    for deg in (3, 7):
        rep = layout_report(A, deg, state)
        surv = perturbation_check(rep["trace"])
        print(f"  degree {deg}: rows {rep['rows']}, new cells {rep['new_cells']} "
              f"(levers.per_call {levers.per_call('anemoi', 4, 7, 128, deg)}), satisfied "
              f"{rep['satisfied']}, row form ok {rep['row_form_ok']}, output = permutation "
              f"{rep['output_matches']}, surviving perturbations {len(surv)}")
    print("check 5: permutations per statement, t = 4: tag in capacity "
          f"{total_perms(4)}, tag in message {total_perms(4, False)}; t = 3, tag in capacity "
          f"{total_perms(3)}")
    for deg in (3, 7):
        rep = layout_report(A, deg, state)
        r = size_from_counts(rep["rows"], rep["new_cells"], deg=deg)
        print(f"check 6: degree {deg}, 80 calls, N = 65,536: {r['expected']:,.0f} B expected "
              f"({r['worst']:,} worst), rows {r['rows']}, omega {r['omega']}")


if __name__ == "__main__":
    main()
