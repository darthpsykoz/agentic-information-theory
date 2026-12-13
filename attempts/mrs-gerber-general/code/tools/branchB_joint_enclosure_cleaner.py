#!/usr/bin/env python3
"""Cleaner-form enclosure re-runs (review response, 2026-11-28).

Runs the C4-B validated enclosure (tools/branchB_joint_enclosure.py,
method UNCHANGED) at the cleaner middle point u_bar' in two forms:
  - "rounded": u = 1.5198887502 (the value printed in the paper, §4.2)
  - "exact":   u = 0.3*log2(3) + 0.7*1.4920 = 1.5198887502163469...
    (the value the paper's f_sym(u_bar',v) and gap were computed at)
The v r-grid is loaded from results/cycle4/branchB_rgrids.json
(same N=52, delta). Outputs (same format as
branchB_joint_enclosure.json):
  results/cycle4/branchB_joint_enclosure_ubar2.json   (rounded)
  results/cycle4/branchB_joint_enclosure_ubar2x.json  (exact)
Re-run: python3 tools/branchB_joint_enclosure_cleaner.py  (~15 s)
"""
import json, os, sys
from mpmath import mp, mpf, log, iv

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

import branchB_joint_enclosure as enc
from branchC_validated import check_tail_bounds

mp.dps = 50


def run(tag, u, u_target=None):
    """u (float) labels the run; u_target (iv interval or decimal string,
    default: the decimal value of u) is what the r-grid is certified for."""
    assert check_tail_bounds(), "tail bounds failed"
    grids = {}
    pts = enc.rgrid_points(u if u_target is None else u_target)
    grids[tag] = dict(u=u, points=pts)
    print(f"r-grid {tag} (u={u!r}): r(0) in [{pts[0][0]:.12f},{pts[0][1]:.12f}], "
          f"r(pi/3) in [{pts[-1][0]:.12f},{pts[-1][1]:.12f}]", flush=True)
    saved = enc.load_rgrids()
    assert saved is not None, \
        "run branchB_joint_enclosure.py first (current-format r-grids needed)"
    grids["v"] = saved["v"]
    assert grids["v"]["u"] == enc.V
    res = enc.enclose_S(tag, u, grids)
    out = {"N": enc.N_CELLS, "delta": enc.DELTA, "v": enc.V, "points": [res]}
    fn = f"results/cycle4/branchB_joint_enclosure_{tag}.json"
    with open(fn, "w") as f:
        json.dump(out, f, indent=1)
    print(f"wrote {fn}", flush=True)
    print(f"VERDICT {tag}: max_S_hi={res['max_S_hi']:.6f} "
          f"margin={res['margin']:.4f} cells={res['n_cells']} "
          f"worst={res['worst']}", flush=True)
    return res


def main():
    u_exact = float(mpf("0.3") * log(3, 2) + mpf("0.7") * mpf("1.4920"))
    # exact irrational value, enclosed in iv (not its binary64 rounding)
    u_exact_iv = iv.mpf("0.3") * iv.log(3) / iv.log(2) + iv.mpf("0.7") * iv.mpf("1.4920")
    run("ubar2", 1.5198887502)
    run("ubar2x", u_exact, u_exact_iv)


if __name__ == "__main__":
    main()
