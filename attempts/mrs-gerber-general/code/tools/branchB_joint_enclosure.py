#!/usr/bin/env python3
"""Branch C4-B (second attempt) — Validated 2-D enclosure for the joint form.

Goal [narrowed]: prove there is NO interior critical point of
J(thP,thQ) = h(rP*rQ, thP+thQ) in the triangle thP+thQ < pi/3 at the
three corner points (u1=1.4920, ubar=1.55690432, u2=1.5848; v=1.1514).

Logic chain (all cited, not redone):
  - C4-A Prop 2 [proved]: sign(dJ/dthP)=sign(mu(R,Phi)-mu_P),
    sign(dJ/dthQ)=sign(mu(R,Phi)-mu_Q); interior critical iff
    mu_P = mu_Q = mu(R,Phi).
  - C4-A Prop 4 [proved]: every interior critical point lies in the
    triangle thP+thQ < pi/3.
  - C4-A Sec 8.1 [proved]: writing |mu(r,th)| = (r/2) sin3th * kappa(r,th),
    any interior critical point in the triangle satisfies the NECESSARY
    condition rtilde_P + rtilde_Q >= 1, where
    rtilde_P = rP * kappa(R,Phi)/kappa(rQ,thQ),
    rtilde_Q = rQ * kappa(R,Phi)/kappa(rP,thP).
  - Hence it SUFFICES to rigorously enclose S := rtilde_P + rtilde_Q
    over the closed triangle and show S < 1 in every cell.
  - Combined with C4-A Prop 3 [proved] (no stationary point on any edge
    interior; (0,0) unique boundary minimiser), this PROVES (0,0) is the
    unique global minimiser of J on [0,pi/3]^2, i.e. the joint form at
    the corner. (The Hessian at (0,0) is then corroboration only: the
    kappa enclosure covers the closed triangle INCLUDING (0,0), because
    kappa(r,th) extends continuously to th=0, pi/3 with finite positive
    values, so no separate disc argument is needed.)

kappa evaluation routes:
  - Series route (C3-C machinery, Atilde/Btilde): kappa = 2|Atilde|/(r*Btilde),
    valid for 2r<1. Used for kappa(R,Phi) (R <= 0.15) and kappa(rP,thP)
    (rP <= 0.262). Rigorous tails as in C3-C (N_SERIES=60).
  - Log-mean route (new, valid for ALL r with p_j>0): with
    A=1+2r c2 < B=1+2r c1 < C=1+2r c0 (c_j = cos(th-2pi j/3)),
    L(X,Y) the logarithmic mean,
    kappa = sqrt(3)*[1/L(A,B) - 1/L(B,C)] / (Btilde*sin(pi/3+th)),
    Btilde = 2r*sqrt(3)*[c0*sin(pi/3-th)/L(B,C) - c2*sin(th)/L(A,B)].
    Derivation: U = s0*L1 - s2*L2 (C3-A Lemma 2) with L1=(C-B)/L(B,C),
    L2=(B-A)/L(A,B), C-B=2r*sqrt(3)*sin(pi/3-th), B-A=2r*sqrt(3)*sin(th),
    s0=sin(th), s2=sin(pi/3-th); so
    U = 2r*sqrt(3)*sin(th)*sin(pi/3-th)*[1/L(B,C)-1/L(A,B)], and
    sin(3th)=4*sin(th)*sin(pi/3-th)*sin(pi/3+th). Hence
    Atilde = U/sin(3th) = (r*sqrt(3)/(2*sin(pi/3+th)))*[1/L(B,C)-1/L(A,B)],
    and kappa = 2|Atilde|/(r*Btilde) gives the formula above.
    Used for kappa(rQ,thQ) (rQ in [0.46,0.57], where the log series
    diverges). Validated against direct mu to ~1e-14 (exploration).
    The log-mean is enclosed by intersecting three valid bounds:
    (a) direct interval formula (B-A)/(ln B - ln A) when A.hi < B.lo;
    (b) [min(A.lo,B.lo), max(A.hi,B.hi)] (log-mean lies between args);
    (c) [sqrt(A.lo*B.lo), (A.hi+B.hi)/2] (geometric/arithmetic bounds).
    No cancellation: 1/L(A,B)-1/L(B,C) is O(1) (e.g. 4.4-0.7 at r=0.57,
    th=30deg) and both Btilde terms are positive.

Grid nodes: th_k = k*pi/(3N) is held as an mpmath.iv interval T_k
built from iv.pi (T_0 = {0}, and T_N contains pi/3 exactly). Cell i
is the hull [T_i.a, T_{i+1}.b], which contains the exact cell
[k pi/(3N), (k+1) pi/(3N)]; all trigonometry (pi/3 - th, pi/3 + th,
th - 2 pi j/3, 3 th, 3 Phi) is evaluated in iv on these hulls, and
sqrt(3) is the iv enclosure iv.sqrt(3). (Revision 2026-12-13: earlier
versions used fl(pi/3) < pi/3, a float delta and a point-float sqrt(3).)

r(theta) enclosures: for each of u1, ubar, u2, v, floats r_lo < r_hi
are found by mpmath bisection at dps=80 and then CERTIFIED by
mpmath.iv: h(r_lo, T_k) > u > h(r_hi, T_k) over the whole node
interval T_k, with u itself an iv enclosure of the decimal parameter
(h strictly decreasing in r: C3-B Sec 1.6). r is non-increasing in th
(r'=-h2/h1<0 on (0,pi/3): C4-A Sec 2), so over an exact cell,
r in [r_lo(T_{i+1}), r_hi(T_i)]. Saved to JSON before the cell loop,
so a truncation loses nothing.

Error accounting: see report; every interval op rounds outward
(>=1 ulp, C3-C's I class); trig/log intervals via mpmath.iv;
series tails rigorous (C3-C); r-grid straddles verified at dps=80;
cell coverage is the full closed triangle (cells with i+j<N).
"""
import json, math, os, sys, time
from math import nextafter, inf

import numpy as np
from mpmath import mp, mpf, iv

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
from branchC_validated import (I, Atilde_I, Btilde_I, check_tail_bounds, h_mp,
                               h_iv, fdown, fup, target_iv)

mp.dps = 80
US = [1.4920, 1.55690432, 1.5848]   # decimal parameters (targets via iv)
V = 1.1514
N_CELLS = 52                      # cells per side; delta = (pi/3)/52 ~ 0.0201
# node k is the iv enclosure of k*pi/(3N); DELTA (float) is a label only
THETA = [iv.mpf(k) * iv.pi / (3 * N_CELLS) for k in range(N_CELLS + 1)]
DELTA = float((iv.pi / (3 * N_CELLS)).mid)
PI3_IV = iv.pi / 3
SQ3_IV = iv.sqrt(3)
GRID_TAG = "iv-pi-nodes-2026-12-13"   # r-grid format; stale files are rebuilt
OUT_DIR = "results/cycle4"
RGRID_FILE = f"{OUT_DIR}/branchB_rgrids.json"
ENC_FILE = f"{OUT_DIR}/branchB_joint_enclosure.json"


# ------------------------------------------------------------- interval helpers
def iv_to_I(lo, hi):
    """mpmath.iv interval [lo,hi] -> float64 I, widened outward 2 ulp."""
    a, b = float(lo), float(hi)
    return I(nextafter(nextafter(a, -inf), -inf),
             nextafter(nextafter(b, inf), inf))

def cos_I(z):
    """cos over an iv interval z, as a float64 I (outward)."""
    w = iv.cos(z)
    return iv_to_I(w.a, w.b)

def sin_I(z):
    w = iv.sin(z)
    return iv_to_I(w.a, w.b)

SQ3_I = iv_to_I(SQ3_IV.a, SQ3_IV.b)

def cell(k):
    """iv hull of the exact cell [k pi/(3N), (k+1) pi/(3N)]."""
    return iv.mpf([THETA[k].a, THETA[k + 1].b])

def log_I(x):
    """log of a positive float64 interval via mpmath.iv (outward)."""
    assert x.lo > 0
    w = iv.log(iv.mpf([x.lo, x.hi]))
    return iv_to_I(w.a, w.b)

def sqrt_I(x):
    assert x.lo >= 0
    a = nextafter(nextafter(math.sqrt(x.lo), -inf), -inf)
    b = nextafter(nextafter(math.sqrt(x.hi), inf), inf)
    return I(a, b)

def logmean_I(X, Y):
    """Rigorous enclosure of L(X,Y)=(Y-X)/(ln Y - ln X), X<Y positive
    intervals. Intersects: (a) direct interval formula when separated,
    (b) [min,max] of the arguments, (c) [geometric, arithmetic] bounds."""
    lo = max(min(X.lo, Y.lo), sqrt_I(X * Y).lo)
    # arithmetic-mean bound rounded up (the float sum rounds to nearest)
    hi = min(max(X.hi, Y.hi), nextafter((X.hi + Y.hi) / 2.0, inf))
    out = I(lo, hi)
    if X.hi < Y.lo:
        direct = (Y - X) / (log_I(Y) - log_I(X))
        out = I(max(out.lo, direct.lo), min(out.hi, direct.hi))
    assert out.lo <= out.hi and out.lo > 0, f"logmean failed: {X} {Y} -> {out}"
    return out


# ------------------------------------------------------------- r(theta) grids
def r_max(th):
    cmin = min(math.cos(th - 2 * math.pi * j / 3) for j in range(3))
    return -1.0 / (2.0 * cmin)

def bisect_r_point(u, th_iv):
    """Certified float enclosure [r_lo, r_hi] of the root r of h(r,th)=u
    for EVERY th in the iv interval th_iv. Candidates come from mpmath
    bisection (dps=80) at the midpoint of th_iv; they are then checked
    with mpmath.iv: h(r_lo, th_iv) > u > h(r_hi, th_iv), u an iv
    enclosure of the parameter (h strictly decreasing in r). Bracket
    [1e-9, r_max(th)]: h(1e-9,th)~log2(3)>u and h(r_max,th)<=1<u."""
    U = target_iv(u)
    target = mp.mpf(U.mid)
    th = (mp.mpf(th_iv.a) + mp.mpf(th_iv.b)) / 2
    # hi slightly BELOW r_max (relative 1e-12): float64 rounding of r_max
    # can put a p_j a hair below 0, making mpmath's log complex (the same
    # trap C3-C logged). h(r_max)<=1<target, so the shrink keeps the bracket.
    lo, hi = mp.mpf("1e-9"), mp.mpf(r_max(float(th))) * (1 - mp.mpf("1e-12"))
    assert h_mp(lo, th) > target and h_mp(hi, th) < target, \
        f"no bracket u={u} th={th}"
    for _ in range(100):
        mid = (lo + hi) / 2
        if h_mp(mid, th) > target:
            lo = mid
        else:
            hi = mid
    r_lo, r_hi = fdown(lo), fup(hi)
    for _ in range(8):                 # step outward until iv certifies
        if h_iv(iv.mpf(r_lo), th_iv).a > U.b:
            break
        r_lo = nextafter(r_lo, -inf)
    else:
        raise AssertionError(f"r_lo straddle failed u={u} th={th}")
    for _ in range(8):
        if h_iv(iv.mpf(r_hi), th_iv).b < U.a:
            break
        r_hi = nextafter(r_hi, inf)
    else:
        raise AssertionError(f"r_hi straddle failed u={u} th={th}")
    return r_lo, r_hi

def rgrid_points(u):
    """Certified r enclosures at all N+1 iv nodes T_k for parameter u."""
    return [list(bisect_r_point(u, THETA[k])) for k in range(N_CELLS + 1)]

def load_rgrids():
    """Load the r-grid JSON if it exists and has the current format."""
    if not os.path.exists(RGRID_FILE):
        return None
    with open(RGRID_FILE) as f:
        data = json.load(f)
    if data.get("grid") != GRID_TAG or data.get("N") != N_CELLS:
        print("ignoring stale", RGRID_FILE, flush=True)
        return None
    return data["grids"]

def build_rgrids():
    """Enclose r(th_k) at every grid node for u1, ubar, u2, v. Saved to
    JSON immediately (incremental: a truncation here loses nothing)."""
    grids = {}
    for key, u in [("u1", US[0]), ("ubar", US[1]), ("u2", US[2]), ("v", V)]:
        pts = rgrid_points(u)
        grids[key] = dict(u=u, points=pts)
        print(f"r-grid {key} (u={u}): r(0) in [{pts[0][0]:.9f},{pts[0][1]:.9f}], "
              f"r(pi/3) in [{pts[-1][0]:.9f},{pts[-1][1]:.9f}]", flush=True)
    os.makedirs(OUT_DIR, exist_ok=True)
    with open(RGRID_FILE, "w") as f:
        json.dump({"N": N_CELLS, "delta": DELTA, "grid": GRID_TAG,
                   "grids": grids}, f, indent=1)
    print("wrote", RGRID_FILE, flush=True)
    return grids


# ------------------------------------------------------------- kappa routes
def kappa_series(rI, xI):
    """kappa = 2|Atilde|/(r*Btilde) via C3-C series (needs 2*r.hi < 1)."""
    q = 2 * rI.hi
    assert q < 1, f"series route invalid: 2r_hi={q}"
    At = Atilde_I(rI, xI, q)
    Bt = Btilde_I(rI, xI, q)
    assert At.hi < 0, f"Atilde not negative: {At}"
    assert Bt.lo > 0, f"Btilde not positive: {Bt}"
    absA = I(-At.hi, -At.lo)
    return (I(2.0) * absA) / (rI * Bt)

def kappa_logmean(rI, th):
    """kappa via the factored log-mean formulas (valid for all r); th is
    the iv hull of the theta-cell."""
    # c_j = cos(th-2pi j/3) over the th-cell, shifts formed with iv.pi
    c = [cos_I(th - 2 * j * iv.pi / 3) for j in range(3)]
    A = I(1.0) + I(2.0) * rI * c[2]
    B = I(1.0) + I(2.0) * rI * c[1]
    C = I(1.0) + I(2.0) * rI * c[0]
    assert A.lo > 0 and B.lo > 0 and C.lo > 0, f"non-positive p factor: {A} {B} {C}"
    LAB = logmean_I(A, B)
    LBC = logmean_I(B, C)
    sin_mid = sin_I(PI3_IV - th)                    # sin(pi/3 - th)
    sin_th = sin_I(th)                              # sin(th)
    sin_p3 = sin_I(PI3_IV + th)                     # sin(pi/3 + th)
    # Btilde = 2r*sqrt3*[c0*sin(pi/3-th)/L(B,C) - c2*sin(th)/L(A,B)]
    term1 = c[0] * sin_mid / LBC
    term2 = c[2] * sin_th / LAB
    Bt = I(2.0) * rI * SQ3_I * (term1 - term2)
    assert Bt.lo > 0, f"Btilde not positive (logmean route): {Bt}"
    # kappa = sqrt3*[1/L(A,B) - 1/L(B,C)] / (Btilde*sin(pi/3+th))
    num = I(1.0) / LAB - I(1.0) / LBC
    assert num.lo > 0, f"kappa numerator not positive: {num}"
    return (SQ3_I * num) / (Bt * sin_p3)


# ------------------------------------------------------------- cell enclosure
def enclose_S(u_key, u, grids):
    """Enclose S = rtilde_P + rtilde_Q over the closed triangle for one
    corner u. Returns dict with max S_hi, worst cell, per-cell data."""
    gu = grids[u_key]["points"]
    gv = grids["v"]["points"]
    cells = []
    max_S_hi = -inf
    worst = None
    t0 = time.time()
    for i in range(N_CELLS):
        thP = cell(i)
        # rP over the cell: r decreasing => [r_lo(T_{i+1}), r_hi(T_i)]
        rP = I(nextafter(gu[i + 1][0], -inf), nextafter(gu[i][1], inf))
        xP = cos_I(3 * thP)
        kP = kappa_series(rP, xP)
        assert kP.lo > 0
        for j in range(N_CELLS - i):
            thQ = cell(j)
            rQ = I(nextafter(gv[j + 1][0], -inf), nextafter(gv[j][1], inf))
            R = rP * rQ
            # Phi = thP + thQ over the two cells; x_Phi = cos(3*Phi)
            xPhi = cos_I(3 * (thP + thQ))
            kR = kappa_series(R, xPhi)
            assert kR.lo > 0
            kQ = kappa_logmean(rQ, thQ)
            assert kQ.lo > 0
            S = rP * (kR / kQ) + rQ * (kR / kP)
            assert S.lo > 0
            if S.hi > max_S_hi:
                max_S_hi = S.hi
                worst = (i, j, S.lo, S.hi)
            cells.append(dict(i=i, j=j, S_lo=S.lo, S_hi=S.hi,
                              kR=[kR.lo, kR.hi], kP=[kP.lo, kP.hi],
                              kQ=[kQ.lo, kQ.hi]))
    dt = time.time() - t0
    print(f"u={u}: {len(cells)} cells, max S_hi={max_S_hi:.6f} "
          f"(margin {1 - max_S_hi:.4f}), worst cell (i,j)={worst[0]},{worst[1]} "
          f"S in [{worst[2]:.6f},{worst[3]:.6f}], {dt:.1f}s", flush=True)
    return dict(u=u, N=N_CELLS, delta=DELTA, n_cells=len(cells),
                max_S_hi=max_S_hi, margin=1 - max_S_hi, worst=worst,
                cells=cells)

def main():
    assert check_tail_bounds()
    only = sys.argv[1] if len(sys.argv) > 1 else "all"
    grids = load_rgrids()
    if grids is not None:
        print("loaded r-grids from", RGRID_FILE, flush=True)
    else:
        grids = build_rgrids()
    keys = {"u1": US[0], "ubar": US[1], "u2": US[2]}
    todo = [only] if only in keys else list(keys)
    out = {"N": N_CELLS, "delta": DELTA, "v": V, "points": []}
    if os.path.exists(ENC_FILE) and only == "all":
        pass  # overwrite below; partial runs write their own file
    for key in todo:
        res = enclose_S(key, keys[key], grids)
        out["points"].append(res)
        assert res["max_S_hi"] < 1.0, f"S_hi >= 1 at u={keys[key]}!"
    tag = only if only in keys else "all"
    fn = ENC_FILE if tag == "all" else f"{OUT_DIR}/branchB_joint_enclosure_{tag}.json"
    with open(fn, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", fn, flush=True)

if __name__ == "__main__":
    main()
