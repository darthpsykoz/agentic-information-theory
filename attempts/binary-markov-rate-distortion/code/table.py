"""Turn run_sandwich.py output (JSON lines on stdin) into the attempt's table (bits)."""
import sys, json
import numpy as np

LN2 = np.log(2.0)
p = 0.25


def h(q):
    return -q * np.log(q) - (1 - q) * np.log1p(-q)


rows = [json.loads(l) for l in sys.stdin if l.strip()]
for D0 in sorted({r["D0"] for r in rows}):
    rs = [r for r in rows if r["D0"] == D0]
    s = np.log((1 - D0) / D0)
    up = sorted((r for r in rs if r["kind"] == "up"), key=lambda r: r["n"])
    lo = sorted((r for r in rs if r["kind"] == "low"), key=lambda r: r["m"])
    best = up[-1]
    Dn = best["D"]
    Rup = best["I"] / LN2
    Flo = max(r["F"] for r in lo)
    Rlo = (Flo - s * Dn) / LN2
    Rslb = (h(p) - h(Dn)) / LN2
    # heuristic Richardson extrapolations in the model F = F_inf + c/n (last two sizes)
    def rich(a, b, ka, kb):
        return (kb * b - ka * a) / (kb - ka)
    Fu = rich(up[-2]["F"], up[-1]["F"], up[-2]["n"], up[-1]["n"])
    Fl = rich(lo[-2]["F"], lo[-1]["F"], lo[-2]["m"] + 1, lo[-1]["m"] + 1)
    print(f"D0={D0:.2f} D_n={Dn:.6f}  SLB={Rslb:.6f}  lower={Rlo:.6f}  upper={Rup:.6f}  "
          f"width={Rup - Rlo:.2e}  gap_lb_over_SLB={Rlo - Rslb:.2e}  "
          f"extrap_up={(Fu - s * Dn) / LN2:.6f} extrap_low={(Fl - s * Dn) / LN2:.6f}")
