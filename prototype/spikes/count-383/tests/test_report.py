import unittest

from count383.report import SHAPE_383, route2_calls, route2_table, table
from count383.stmt import ROUNDS, overhead, stmt_for


class TestReport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = table()

    def test_route2_calls_wots_w16_h20(self):
        self.assertEqual(route2_calls(16, 20), 67 * 15 + 66 + 20)  # len = 64 + 3 at 256 bits

    def test_route2_calls_w4(self):
        self.assertEqual(route2_calls(4, 10), 133 * 3 + 132 + 10)  # len = 128 + 5

    def test_table_has_both_call_counts_and_levels(self):
        self.assertEqual({r["calls"] for r in self.rows}, {80, 86})
        self.assertEqual({r["lam"] for r in self.rows}, {128, 192})

    def test_bytes_monotone_in_calls(self):
        key = lambda r: tuple(r[k] for k in ("family", "field", "t", "alpha", "lam", "N", "option"))
        by = {(key(r), r["calls"]): r for r in self.rows}
        pairs = 0
        for (k, c), r in by.items():
            if c == 80:
                self.assertGreaterEqual(by[(k, 86)]["bytes_expected"], r["bytes_expected"], k)
                pairs += 1
        self.assertGreater(pairs, 0)
        self.assertEqual(pairs, len(self.rows) // 2)

    def test_shape_383_overhead_pinned(self):
        self.assertEqual(overhead(2, 2, 32, 1), (390, 464))

    def test_row_statement_uses_shape_383(self):
        r = next(r for r in self.rows if r["lam"] == 128 and r["calls"] == 80)
        perm = ROUNDS[(r["family"], r["t"], r["alpha"], r["lam"])]
        self.assertEqual(r["rows"], stmt_for(80, perm, **SHAPE_383).rows)
        self.assertEqual(r["omega"], stmt_for(80, perm, **SHAPE_383).omega)

    def test_field_alpha_validity_and_edge_key(self):
        for r in self.rows:
            if r["field"] == "p":
                self.assertEqual(r["alpha"], 7)
            self.assertIn("s_at_edge", r)
        self.assertEqual({r["option"] for r in self.rows}, {"free", "cap1024"})

    def test_cap1024_respects_cap(self):
        for r in self.rows:
            if r["option"] == "cap1024":
                self.assertLessEqual(2 * r["s"] + r["sp"], 1024)
                self.assertLessEqual(r["s"], 512)

    def test_route2_table_runs(self):
        rs = route2_table(Ns=(1024,))
        self.assertEqual({(r["w"], r["h"]) for r in rs}, {(4, 10), (4, 20), (16, 10), (16, 20)})
        for r in rs:
            self.assertEqual(r["calls"], 80 + 2 * route2_calls(r["w"], r["h"]))


if __name__ == "__main__":
    unittest.main()
