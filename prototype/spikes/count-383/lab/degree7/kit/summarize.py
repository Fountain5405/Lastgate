"""Prints median, q1, q3 and IQR of prove_ms and verify_ms from `measure synth` JSON files.
Quartiles: statistics.quantiles(n=4, method="inclusive"). Stdlib only. Usage: python3 -I summarize.py <json>..."""
import json
import statistics
import sys

print("| d | N | runs | all verified | prove median | prove q1 | prove q3 | prove IQR | verify median | verify q1 | verify q3 | verify IQR | bytes |")
print("|" + "---|" * 13)
for path in sys.argv[1:]:
    m = json.load(open(path))
    ps = m["proofs"]
    row = [m["d"], m["N"], len(ps), all(p["verified"] for p in ps)]
    for key in ("prove_ms", "verify_ms"):
        xs = [p[key] for p in ps]
        q1, med, q3 = statistics.quantiles(xs, n=4, method="inclusive")
        row += [f"{med:.1f}", f"{q1:.1f}", f"{q3:.1f}", f"{q3 - q1:.1f}"]
    row.append(",".join(str(b) for b in sorted({p["bytes"] for p in ps})))
    print("| " + " | ".join(str(x) for x in row) + " |")
print("times in ms (prove and verify calls only, warm; see measure's README)")
