import random
import unittest

from count383 import arity as A
from count383.levers import run
from count383.report import SHAPE_383, SHAPE_383_3ARY
from count383.size import P383, Stmt
from count383.stmt import (ROUNDS, STAGE_A_CALLS, STAGE_A_PERM, calls_for, level_cost, levels,
                           overhead, stmt_for)

SMALL_P = 101


class TestArityTwoUnchanged(unittest.TestCase):
    def test_overhead_and_stage_a(self):
        self.assertEqual(overhead(2, 2, 32, 1, arity=2), (390, 464))
        self.assertEqual(overhead(2, 2, 32, 8, arity=2), (838, 1430))
        self.assertEqual(stmt_for(STAGE_A_CALLS, STAGE_A_PERM, arity=2), Stmt(14158, 14750, 3))
        for shape in [(2, 2, 32, 1), (2, 2, 32, 8), (1, 3, 20, 4), (3, 1, 16, 2)]:
            self.assertEqual(overhead(*shape, arity=2), overhead(*shape))

    def test_suite1_size(self):
        self.assertEqual(round(run("poseidon", "p", 4, 7, 65536, 80)["bytes_expected"]), 167780)
        self.assertEqual(round(run("poseidon", "p", 4, 7, 65536, 80, shape=dict(SHAPE_383, arity=2))
                               ["bytes_expected"]), 167780)


class TestArityThreeCount(unittest.TestCase):
    def test_levels_and_calls(self):
        self.assertEqual((levels(2), levels(3)), (32, 21))
        self.assertTrue(3 ** 20 < 2 ** 32 <= 3 ** 21)
        self.assertEqual([calls_for(a, mk) for a in (2, 3) for mk in (True, False)], [80, 78, 58, 56])

    def test_hand_count(self):
        # Per input and level: R1-R4 (4 rows); cells t, q, a, b, d0, d2 (6).
        self.assertEqual(level_cost(3, 1), (4, 6))
        self.assertEqual(len(A.level_rows(0, P383)), 4)
        self.assertEqual(len(A.honest_level(0, 1, 5, 6, 7, P383)) - 1, 6)  # minus the toy cur cell
        self.assertEqual(level_cost(2, 1), (2, 3))
        self.assertEqual(level_cost(3, 8), (18, 34))
        # rows: 64*4 amount + 6 carry + 2 inputs * 21 levels * 4 = 256 + 6 + 168 = 430
        # cells: 2*(3 + 64 + 21*6) + 2*(2 + 64) + 6 = 386 + 132 + 6 = 524
        self.assertEqual(overhead(**SHAPE_383_3ARY), (430, 524))
        self.assertEqual(overhead(**SHAPE_383_3ARY, range_bits=32), (430 + 64, 524 + 64))
        perm = ROUNDS[("poseidon", 4, 7, 128)]
        self.assertEqual(stmt_for(56, perm, **SHAPE_383_3ARY), Stmt(430 + 56 * 234, 524 + 56 * 234, 3))


class TestToyConstraints(unittest.TestCase):
    def test_honest_levels_place_cur_at_slot_t(self):
        rng = random.Random(1)
        for deg in (3, 7):
            for t in (0, 1, 2):
                cur, a, b = (rng.randrange(P383) for _ in range(3))
                w = A.honest_level(0, t, cur, a, b, P383)
                self.assertTrue(A.level_ok(0, w, P383, deg))
                self.assertEqual(A.slots(0, w, P383), [(cur, a, b), (a, cur, b), (a, b, cur)][t])

    def test_invalid_trit_rejected(self):
        rng = random.Random(2)
        for t in [3, P383 - 1, (P383 + 1) // 2] + [rng.randrange(3, P383) for _ in range(20)]:
            w = A.honest_level(0, t, 5, 6, 7, P383)  # q, d0, d2 as R1, R3, R4 force them
            self.assertFalse(A.level_ok(0, w, P383))
            self.assertFalse(A.check_row(A.level_rows(0, P383)[1], w, P383))

    def test_exhaustive_small_field(self):
        # Every (t, q) in F_101^2 satisfying R1 and R2 has t in {0, 1, 2}; d0, d2 are then
        # forced by R3, R4, and the slots are (cur, a, b) permuted with cur at slot t.
        p, cur, a, b = SMALL_P, 11, 22, 33
        r1, r2 = A.level_rows(0, p)[:2]
        sols = [(t, q) for t in range(p) for q in range(p)
                if A.check_row(r1, {"t0": t, "q0": q}, p) and A.check_row(r2, {"t0": t, "q0": q}, p)]
        self.assertEqual(sols, [(0, 0), (1, 0), (2, 2)])
        for t, _ in sols:
            w = A.honest_level(0, t, cur, a, b, p)
            self.assertTrue(A.level_ok(0, w, p))
            s = A.slots(0, w, p)
            self.assertEqual((s[t], sorted(s)), (cur, sorted([cur, a, b])))
            for d0 in range(p):  # R3 has exactly one d0
                self.assertEqual(A.check_row(A.level_rows(0, p)[2], dict(w, d00=d0), p), d0 == w["d00"])

    def test_no_constant_in_aq_or_e(self):
        with self.assertRaises(ValueError):
            A.check_row(({}, {A.ONE: 1}, {}, {}), {}, P383)
        for row in A.level_rows(0, P383) + A.range_rows(4):
            self.assertNotIn(A.ONE, row[1])
            self.assertNotIn(A.ONE, row[3])

    def test_index_unique(self):
        def idx(ts, p):
            return A._ev(A.index_form(len(ts)), {f"t{k}": v for k, v in enumerate(ts)}, p)

        vecs = [(x, y, z, u) for x in range(3) for y in range(3) for z in range(3) for u in range(3)]
        self.assertEqual(len({idx(v, SMALL_P) for v in vecs}), 81)  # 3^4 <= 101: injective
        self.assertEqual(sorted(idx(v, P383) for v in vecs), list(range(81)))
        vecs5 = [v + (w,) for v in vecs for w in range(3)]
        self.assertLess(len({idx(v, SMALL_P) for v in vecs5}), 243)  # 3^5 > 101 would alias
        self.assertLess(3 ** 21, P383)

    def test_range_bits_reject_out_of_range(self):
        # Toy: depth 3 (27 slots), r = 4 (index < 16), p = 101.
        p, depth, r = SMALL_P, 3, 4
        for v in range(p):  # booleanity row: only 0 and 1
            self.assertEqual(A.check_row(A.range_rows(1)[0], {"beta0": v}, p), v in (0, 1))
        lin = A.range_linear(depth, r)
        for i in range(27):
            ts = {f"t{k}": (i // 3 ** k) % 3 for k in range(depth)}
            hits = [m for m in range(16) if A.linear_ok(lin, dict(ts, **{f"beta{j}": (m >> j) & 1
                                                                         for j in range(r)}), p)]
            self.assertEqual(hits, [i] if i < 16 else [])

    def test_standalone_trit_rows(self):
        for row, deg, poly in ((A.TRIT_ROW_DEG3, 3, [0, 2, -3, 1]),
                               (A.TRIT_ROW_DEG7, 7, [0, 62, -63, 0, 0, 0, 0, 1])):
            self.assertEqual(A.count_roots(poly, P383), 3)
            for t in (0, 1, 2):
                self.assertTrue(A.check_row(row, {"t": t}, P383, deg))
            for t in (3, P383 - 1, 12345):
                self.assertFalse(A.check_row(row, {"t": t}, P383, deg))
        self.assertEqual(A.count_roots([0, -1, 0, 0, 0, 0, 0, 1], P383), 7)  # t^7 - t: not usable


class TestAritySizes(unittest.TestCase):
    def test_56_calls(self):
        got = {(lam, d): round(A.size_row("poseidon", 3, False, 65536, lam, d)["bytes_expected"])
               for lam in (128, 192) for d in (3, 7)}
        self.assertEqual(got, {(128, 3): 137936, (128, 7): 81209, (192, 3): 218229, (192, 7): 127093})

    def test_reviewer_figures_and_delta(self):
        for c, d, fig, binary_rows, three_ary, delta in A.reviewer_delta():
            self.assertEqual(round(binary_rows), fig)  # reviewer = binary per-level rows
            self.assertEqual(round(delta), {3: 768, 7: 720}[d])


class TestTargetSizes(unittest.TestCase):
    def test_classical_128_matches_size_row(self):
        for arity, mk in ((2, True), (3, False)):
            for d in (3, 7):
                t = A.target_row("poseidon", arity, mk, 65536, "classical-128", d)
                u = A.size_row("poseidon", arity, mk, 65536, 128, d)
                self.assertEqual(t, dict(u, target="classical-128"))

    def test_planned_design_quantum(self):
        # 3-ary, no MK, 56 calls, N = 65,536, Poseidon t = 4, x^7, p.
        exp = {("quantum-128-common", 3): 227891, ("quantum-128-common", 7): 134251,
               ("quantum-128-strict", 3): 306944, ("quantum-128-strict", 7): 174191}
        for (target, d), v in exp.items():
            self.assertEqual(round(A.target_row("poseidon", 3, False, 65536, target, d)
                                   ["bytes_expected"]), v)


if __name__ == "__main__":
    unittest.main()
