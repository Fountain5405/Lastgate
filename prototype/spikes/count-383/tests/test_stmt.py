import unittest

from count383.size import Stmt
from count383.stmt import (Perm, ROUNDS, ROUND_COUNTS, STAGE_A_CALLS,
                           STAGE_A_PERM, overhead, stmt_for)


class TestStmt(unittest.TestCase):
    def test_reproduces_stage_a(self):
        # D1 spec 2.3 (90 calls) and 2.2 (width 16, 4+4+20 rounds, x^3).
        self.assertEqual(stmt_for(STAGE_A_CALLS, STAGE_A_PERM),
                         Stmt(14158, 14750, 3))

    def test_overhead_at_stage_a_shape(self):
        self.assertEqual(overhead(2, 2, 32, 8), (838, 1430))

    def test_x7_costs_more_than_x3(self):
        a = stmt_for(80, Perm(3, 8, 46, 3))
        b = stmt_for(80, Perm(3, 8, 46, 7))
        self.assertGreater(b.omega, a.omega)
        self.assertGreater(b.rows, a.rows)

    def test_round_table_levels(self):
        self.assertEqual(ROUNDS[("poseidon", 3, 7, 128)], Perm(3, 8, 46, 7))
        self.assertEqual(ROUNDS[("poseidon", 3, 7, 192)], Perm(3, 8, 70, 7))
        self.assertEqual(ROUND_COUNTS[("anemoi", 4, 7, 192)], 17)

    def test_slope_in_calls(self):
        # The plan's proportional form (omega(160) == 2*omega(80)) contradicts
        # the exact stage-A overhead, so the slope per call is tested instead.
        p = ROUNDS[("poseidon", 3, 7, 128)]  # 70 S-boxes * 3 cells
        a, b = stmt_for(80, p), stmt_for(160, p)
        self.assertEqual(b.omega - a.omega, 80 * 70 * 3)
        self.assertEqual(b.rows - a.rows, 80 * 70 * 3)

    def test_digest_width_shrinks_overhead(self):
        self.assertLess(sum(overhead(2, 2, 32, 1)), sum(overhead(2, 2, 32, 8)))


if __name__ == "__main__":
    unittest.main()
