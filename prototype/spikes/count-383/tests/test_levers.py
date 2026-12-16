import math
import random
import unittest

from count383.levers import (FLYSTEL_ROWS, NONCE_BYTES, SBOX_ROWS, TARGETS, run, run_target, addition_chain_length, best_x,
                             field_for, grinding_table, mmult_for, per_call, size_x, stmt_x,
                             taup_for)
from count383.report import SHAPE_383
from count383.size import D1_STMT, KOALA, P383, Q383, Field, Stmt, _taup, best, size
from count383.stmt import ROUNDS, overhead, stmt_for

SUITE1 = stmt_for(80, ROUNDS[("poseidon", 4, 7, 128)], **SHAPE_383)
FP = Field(P383, 1, 48, None)


def base(r):
    """size_x() result without its extra tau' key, to compare with size()."""
    return r and {k: v for k, v in r.items() if k != "taup"}


def row(aS, aQ, bQ, e, p, d=3):
    """D1 row form (C) of spec 2.6, generalised to degree d: aS^d + aQ*bQ - e."""
    return (pow(aS, d, p) + aQ * bQ - e) % p


class TestCosts(unittest.TestCase):
    def test_sbox_and_flystel_tables(self):
        self.assertEqual(SBOX_ROWS, {(3, 3): 1, (5, 3): 3, (7, 3): 3, (7, 7): 1})
        self.assertEqual(FLYSTEL_ROWS, {(3, 3): 2, (5, 3): 5, (7, 3): 5, (7, 7): 2})

    def test_rescue_per_call(self):
        # 2 * t * R * k: forward and inverse S-boxes cost the same k rows (levers.py item 3).
        exp = {(3, 7, 128): 2 * 3 * 12 * 3, (4, 7, 128): 2 * 4 * 9 * 3,
               (3, 5, 128): 2 * 3 * 14 * 3, (4, 5, 128): 2 * 4 * 11 * 3,
               (3, 3, 128): 2 * 3 * 18 * 1, (4, 3, 128): 2 * 4 * 14 * 1,
               (3, 7, 192): 2 * 3 * 17 * 3, (4, 7, 192): 2 * 4 * 14 * 3}
        self.assertEqual(exp[(3, 7, 128)], 216)
        self.assertEqual(exp[(3, 3, 128)], 108)
        for (t, a, lam), v in exp.items():
            self.assertEqual(per_call("rescue-prime", t, a, lam), v)

    def test_anemoi_per_call(self):
        # R * l * Flystel rows, l = 2 at t = 4.
        self.assertEqual(per_call("anemoi", 4, 7), 13 * 2 * 5)  # 130
        self.assertEqual(per_call("anemoi", 4, 5), 14 * 2 * 5)  # 140
        self.assertEqual(per_call("anemoi", 4, 3), 14 * 2 * 2)  # 56
        self.assertEqual(per_call("anemoi", 4, 7, 192), 17 * 2 * 5)  # 170

    def test_degree7_per_call(self):
        self.assertEqual(per_call("poseidon", 4, 7, deg=7), 4 * 8 + 46)  # 78
        self.assertEqual(per_call("poseidon", 3, 7, deg=7), 3 * 8 + 46)  # 70
        self.assertEqual(per_call("rescue-prime", 3, 7, deg=7), 2 * 3 * 12)  # 72
        self.assertEqual(per_call("rescue-prime", 4, 7, deg=7), 2 * 4 * 9)  # 72
        self.assertEqual(per_call("anemoi", 4, 7, deg=7), 13 * 2 * 2)  # 52
        with self.assertRaises(KeyError):
            per_call("poseidon", 4, 5, deg=7)

    def test_poseidon_matches_stmt_for(self):
        for key, perm in ROUNDS.items():
            fam, t, a, lam = key
            self.assertEqual(stmt_x(fam, t, a, 80, lam), stmt_for(80, perm, **SHAPE_383))

    def test_const_cell(self):
        rows, cells = overhead(**SHAPE_383)
        st = stmt_x("anemoi", 4, 7, 80)
        self.assertEqual(st, Stmt(rows + 80 * 130, cells + 80 * 130 + 1, 3))
        self.assertEqual(stmt_x("rescue-prime", 4, 7, 80, deg=7).mmult, 5)


class TestLayouts(unittest.TestCase):
    """Honest witnesses satisfy every row of the stated layouts (the row counts above)."""

    def setUp(self):
        self.rng = random.Random(6)

    def test_rescue_inverse_rows(self):
        for p in (P383, Q383):
            for a in ((7,) if p == P383 else (3, 5, 7)):
                inv = pow(a, -1, p - 1)
                x = self.rng.randrange(p)
                y = pow(x, inv, p)
                if a == 3:
                    rows = [row(y, 0, 0, x, p)]
                else:
                    y3 = pow(y, 3, p)
                    y4 = y3 * y % p
                    last = (y4, y) if a == 5 else (y4, y3)
                    rows = [row(y, 0, 0, y3, p), row(0, y3, y, y4, p), row(0, *last, x, p)]
                self.assertEqual(len(rows), SBOX_ROWS[(a, 3)])
                self.assertEqual(set(rows), {0})
                if a == 7:  # degree-7 row: aS = y, e = x
                    self.assertEqual(row(y, 0, 0, x, p, 7), 0)

    def test_anemoi_flystel_rows(self):
        # anemoi.sage evaluate_sbox: x -= b*y^2; y -= x^(1/a); x += b*y^2 + delta.
        for p, a in ((P383, 7), (Q383, 3), (Q383, 5), (Q383, 7)):
            b, delta = self.rng.randrange(1, p), self.rng.randrange(p)
            x, y = self.rng.randrange(p), self.rng.randrange(p)
            x1 = (x - b * y * y) % p
            v = (y - pow(x1, pow(a, -1, p - 1), p)) % p
            u = (x1 + b * v * v + delta) % p
            w = (y - v) % p
            if a == 3:
                rows = [row(w, b * y % p, y, x, p), row(w, b * v % p, v, (u - delta) % p, p)]
            else:
                w3 = pow(w, 3, p)
                w4 = w3 * w % p
                W = w4 * (w if a == 5 else w3) % p
                rows = [row(w, 0, 0, w3, p), row(0, w3, w, w4, p),
                        row(0, w4, w if a == 5 else w3, W, p),
                        row(0, b * y % p, y, (x - W) % p, p),
                        row(0, b * v % p, v, (u - W - delta) % p, p)]
            self.assertEqual(len(rows), FLYSTEL_ROWS[(a, 3)])
            self.assertEqual(set(rows), {0})
            if a == 7:
                d7 = [row(w, b * y % p, y, x, p, 7), row(w, b * v % p, v, (u - delta) % p, p, 7)]
                self.assertEqual(len(d7), FLYSTEL_ROWS[(7, 7)])
                self.assertEqual(set(d7), {0})


class TestDegree(unittest.TestCase):
    def test_addition_chains(self):
        self.assertEqual([addition_chain_length(d) for d in (1, 2, 3, 5, 7, 15)], [0, 1, 2, 3, 4, 5])

    def test_taup(self):
        self.assertEqual(taup_for(14, 3), 66)  # spec 1.2
        self.assertEqual(taup_for(13, 7), 8 * 13 + 14)
        self.assertEqual(mmult_for(3), 3)
        self.assertEqual(mmult_for(7), 5)
        for rows in (2, 1000, 14158, 19110, 70000):
            st = Stmt(rows, 1, 3)
            self.assertEqual(taup_for((rows - 1).bit_length(), 3), _taup(st))

    def test_mmult_must_match(self):
        with self.assertRaises(ValueError):
            size_x(128, 4096, 64, FP, SUITE1, deg=7)


class TestSizeX(unittest.TestCase):
    def test_equals_size_at_defaults(self):
        for f, st, lam in ((FP, SUITE1, 128), (Field(KOALA, 5, 4, 1024), D1_STMT, 128),
                           (Field(KOALA, 4, 4, 1024), D1_STMT, 100)):
            for N in (1024, 65536):
                for s in (1, 17, 64, 162, 400):
                    self.assertEqual(base(size_x(lam, N, s, f, st)), size(lam, N, s, f, st))

    def test_d1_known_answers_via_best_x(self):
        for lam, eta in ((128, 5), (100, 4)):
            f = Field(KOALA, eta, 4, 1024)
            for N in (1024, 4096, 16384, 65536):
                self.assertEqual(base(best_x(lam, N, f, D1_STMT, 512)), best(lam, N, f, D1_STMT))

    def test_suite1_reproduced(self):
        for N in (1024, 4096, 16384, 65536):
            self.assertEqual(base(best_x(128, N, FP, SUITE1)), best(128, N, FP, SUITE1, N // 2))
        r = best_x(128, 65536, FP, SUITE1, grind=0)
        self.assertEqual(round(r["expected"]), 167780)

    def test_early_stop_equals_plain_scan(self):
        st7 = stmt_x("anemoi", 4, 7, 80, deg=7)
        for st, d, g in ((SUITE1, 3, 0), (SUITE1, 3, 16), (st7, 7, 0), (st7, 7, 32)):
            b = best_x(128, 4096, FP, st, 2048, d, g)
            rows = [r for r in (size_x(128, 4096, s, FP, st, d, g) for s in range(1, 2049)) if r]
            self.assertEqual(b, min(rows, key=lambda r: (r["expected"], r["s"])))


class TestGrinding(unittest.TestCase):
    def test_g0_table_value(self):
        r = grinding_table(gs=(0,), calls=(80,))[0]
        self.assertEqual(round(r["bytes_expected"]), 167780)

    def test_monotone(self):
        # Among g > 0 more grinding never increases the size; against g = 0 a grinding row
        # costs at most the 8 nonce bytes (when s' does not drop).
        for st, d in ((SUITE1, 3), (stmt_x("anemoi", 4, 7, 86, deg=7), 7)):
            for N in (4096, 65536):
                e0 = best_x(128, N, FP, st, deg=d)["expected"]
                prev = None
                for g in range(4, 33, 4):
                    e = best_x(128, N, FP, st, deg=d, grind=g)["expected"]
                    self.assertLessEqual(e, e0 + NONCE_BYTES)
                    if prev is not None:
                        self.assertLessEqual(e, prev)
                    prev = e

    def test_nonce_bytes(self):
        self.assertEqual(NONCE_BYTES, 8)
        a = size_x(128, 65536, 162, FP, SUITE1)
        b = size_x(128, 65536, 162, FP, SUITE1, grind=1)
        self.assertEqual(a["sp"], b["sp"])  # one bit of grinding does not move s' here
        self.assertEqual(b["fixed"], a["fixed"] + 8)
        r = grinding_table(gs=(32,), calls=(80,))[0]
        self.assertEqual(round(r["bytes_expected"]), 137961)

    def test_best_x_no_feasible_s(self):
        with self.assertRaises(ValueError):
            best_x(128, 1024, Field(P383, 1, 48, 2), SUITE1, s_max=4)  # cap 2s + s' <= 2: none

    def test_rules_exact_under_grinding(self):
        for g in (0, 16, 24, 32):
            for s in (64, 123, 162):
                r = size_x(128, 65536, s, FP, SUITE1, grind=g)
                sp, ed = r["sp"], r["eta_decs"]
                # R1 at lambda - g, exact: sp is the least value meeting it.
                self.assertLessEqual(math.comb(2 * s + sp - 1, sp) << (128 - g), math.comb(65536, sp))
                for j in range(1, sp):
                    self.assertGreater(math.comb(2 * s + j - 1, j) << (128 - g), math.comb(65536, j))
                # R2 stays at lambda, exact.
                c = math.comb(65536, s + sp + 1) << 128
                self.assertTrue(P383 ** ed >= c > P383 ** (ed - 1))


class TestTargets(unittest.TestCase):
    def test_target_names(self):
        self.assertEqual(set(TARGETS), {"classical-128", "classical-192", "quantum-128-common",
                                        "quantum-128-strict"})

    def test_defaults_unchanged(self):
        # digest, tape and round_lam left unset, or set to their defaults, change nothing.
        a = run("poseidon", "p", 4, 7, 65536, 80)
        b = run("poseidon", "p", 4, 7, 65536, 80, 128, digest=32, tape=16, round_lam=128)
        self.assertEqual(a, b)
        self.assertEqual(round(a["bytes_expected"]), 167780)
        self.assertEqual(run_target("classical-128", "poseidon", "p", 4, 7, 65536, 80), a)
        c = run_target("classical-192", "poseidon", "p", 4, 7, 65536, 80)
        self.assertEqual(round(c["bytes_expected"]), 266901)

    def test_quantum_80_call_figures(self):
        # QUANTUM.md section 0: binary, 80 calls, N = 65,536 (computed there).
        exp = {("quantum-128-common", 3): 280006, ("quantum-128-common", 7): 157291,
               ("quantum-128-strict", 3): 377792, ("quantum-128-strict", 7): 207276}
        for (target, d), v in exp.items():
            r = run_target(target, "poseidon", "p", 4, 7, 65536, 80, d)
            self.assertEqual(round(r["bytes_expected"]), v, (target, d))


if __name__ == "__main__":
    unittest.main()
