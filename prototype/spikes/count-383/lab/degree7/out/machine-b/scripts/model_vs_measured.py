"""Measured proof bytes (measure synth JSON) next to the count383 prediction. Stdlib only.
Usage: python3 -I model_vs_measured.py <.../prototype/spikes/count-383> <synth json>...
Model call per (d, N): best_x(128, N, Field(KOALA, 5, 4, 1024), Stmt(rows, omega, mmult_for(d)), 512, deg=d)."""
import json
import statistics
import sys

sys.path.insert(0, sys.argv[1])
from count383.levers import best_x, mmult_for  # noqa: E402
from count383.size import KOALA, Field, Stmt  # noqa: E402

F = Field(KOALA, 5, 4, 1024)
print("| d | N | rows | omega | tau' | m_mult | s meas/model | s' meas/model | eta_decs meas/model | n meas/model "
      "| fixed meas | fixed model | proofs | bytes mean (min..max) | model expected | mean - expected | model worst |")
print("|" + "---|" * 17)
for path in sys.argv[2:]:
    m = json.load(open(path))
    d, N, rows, omega = m["d"], m["N"], m["rows"], m["omega"]
    r = best_x(128, N, F, Stmt(rows, omega, mmult_for(d)), 512, deg=d)
    assert r["taup"] == m["tau_prime"] and mmult_for(d) == m["m_mult"]
    b = [p["bytes"] for p in m["proofs"]]
    mean = statistics.fmean(b)
    print(f"| {d} | {N} | {rows} | {omega} | {m['tau_prime']} | {m['m_mult']} | {m['s']}/{r['s']} | {m['s_prime']}/{r['sp']} "
          f"| {m['eta_decs']}/{r['eta_decs']} | {m['n']}/{r['n']} | {m['fixed_len']} | {r['fixed']} | {len(b)} "
          f"| {mean:.1f} ({min(b)}..{max(b)}) | {r['expected']:.1f} | {mean - r['expected']:+.1f} | {r['worst']} |")
    print(f"<!-- call: best_x(128, {N}, Field(KOALA, 5, 4, 1024), Stmt({rows}, {omega}, mmult_for({d})), 512, deg={d}) "
          f"-> {json.dumps({k: r[k] for k in ('s', 'sp', 'eta_decs', 'n', 'taup', 'fixed', 'expected', 'worst')})}; "
          f"measured a_mt mean {statistics.fmean(p['a_mt'] for p in m['proofs']):.2f}, model a_mt expected {r['amt'][0]:.2f}, "
          f"binary a_mt_expected {m['a_mt_expected']:.2f} -->")
