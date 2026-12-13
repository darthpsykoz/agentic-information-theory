#!/usr/bin/env python3
"""Referee: rigorous (outward-rounded interval) branch-and-bound UPPER bound on the maximum of
EGN's Theorem 2 closed form (arXiv:2101.11139v3, eqs. (21)-(22)) for a scalar Gaussian relay
channel with unit powers and SNRs (S12, S13, S23).

Rewriting used (exact algebra, x = S12 (1-rho^2) alpha):
  R = 1/2 log(q S12 + 1) + 1/2 log(q alpha S13 + 1)
      - 1/2 log( 1 + (sqrt x + sigma sqrt beta)^2 / (beta (1 - sigma^2)) ),
since beta + x + 2 sigma sqrt(x beta) = (sqrt x + sigma sqrt beta)^2 + beta (1 - sigma^2).
Feasible set: alpha, beta in [0,1], rho in [-1,1], |sigma| <= 1, (1-alpha)(1-beta) >= sigma^2 alpha beta,
with sigma, T, lambda_max as in EGN Theorem 2.  A box is discarded if it is certainly infeasible;
otherwise sigma is intersected with [-1,1] (only feasible points matter).
Pure-Python interval arithmetic with one-ulp outward rounding after every operation.

Usage: python3 referee_egn_interval.py S12 S13 S23 TARGET_BITS [MAXBOXES]
Prints CERTIFIED if every box has upper bound <= TARGET_BITS.
"""
import sys, math, heapq
nu, nd = (lambda v: math.nextafter(v, math.inf)), (lambda v: math.nextafter(v, -math.inf))
LN2_LO = nd(math.log(2))

def I(a, b=None): return (a, a if b is None else b)
def add(x, y): return (nd(x[0]+y[0]), nu(x[1]+y[1]))
def sub(x, y): return (nd(x[0]-y[1]), nu(x[1]-y[0]))
def mul(x, y):
    p = [x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]]
    return (nd(min(p)), nu(max(p)))
def div(x, y):
    assert y[0] > 0, y
    p = [x[0]/y[0], x[0]/y[1], x[1]/y[0], x[1]/y[1]]
    return (nd(min(p)), nu(max(p)))
def sqrt(x): return (nd(math.sqrt(max(x[0], 0.0))), nu(math.sqrt(max(x[1], 0.0))))
def sq(x):
    lo = 0.0 if x[0] <= 0 <= x[1] else min(x[0]**2, x[1]**2)
    return (nd(lo) if lo > 0 else 0.0, nu(max(x[0]**2, x[1]**2)))
def log_hi(x):  # upper bound of log over x (x[1] > 0)
    return nu(math.log(x[1]) * 1.0) + 1e-15
def log_lo(x):
    return nd(math.log(x[0])) - 1e-15
def imin(x, y): return (min(x[0], y[0]), min(x[1], y[1]))

def ub_box(S, al, be, rh):
    """Return None if box certainly infeasible, else an upper bound on R (nats)."""
    S12, S13, S23 = I(S[0]), I(S[1]), I(S[2])
    r1323 = sqrt(mul(S13, S23))
    q = sub(I(1.0), sq(rh)); q = (max(q[0], 0.0), q[1])
    qS12 = mul(q, S12)
    x = mul(qS12, al)
    A = add(S12, I(1.0))
    m = add(add(add(I(1.0), S13), S23), mul(mul(I(2.0), rh), r1323))
    m = (max(m[0], 0.0), m[1])
    Bn = add(add(add(add(mul(mul(S23, S12), q), S13), S23), add(S12, I(2.0))), mul(mul(I(2.0), rh), r1323))  # = -B
    disc = sub(sq(Bn), mul(mul(I(4.0), A), m)); disc = (max(disc[0], 0.0), disc[1])
    lam = div(add(Bn, sqrt(disc)), mul(I(2.0), A))
    T = imin(div(m, add(qS12, I(1.0))), lam)
    if T[0] <= 0:
        return math.inf
    xb = mul(x, be)
    den = mul(I(2.0), sqrt(xb))
    # upper bound on rate part that does not involve sigma
    base = 0.5*(log_hi(add(qS12, I(1.0))) + log_hi(add(mul(mul(q, al), S13), I(1.0))))
    if den[0] <= 0:
        sig = (-1.0, 1.0)  # sigma formula unbounded on this box; only |sigma| <= 1 is used
    else:
        sig = sub(div(add(mul(mul(q, al), S13), I(1.0)), mul(T, den)), div(add(x, be), den))
    s_lo, s_hi = max(sig[0], -1.0), min(sig[1], 1.0)
    if s_lo > s_hi:
        return None
    sig = (s_lo, s_hi)
    # infeasibility: sigma^2 alpha beta > (1-alpha)(1-beta) on the whole box
    viol = sub(mul(sq(sig), mul(al, be)), mul(sub(I(1.0), al), sub(I(1.0), be)))
    if viol[0] > 0:
        return None
    num = sq(add(sqrt(x), mul(sig, sqrt(be))))
    dd = mul(be, sub(I(1.0), sq(sig)))
    if dd[1] <= 0:
        return None
    ratio_lo = nd(num[0] / dd[1]) if num[0] > 0 else 0.0
    return base - 0.5*log_lo((nd(1.0 + ratio_lo), 0))

def main():
    S = tuple(float(v) for v in sys.argv[1:4]); target = float(sys.argv[4])
    maxboxes = int(sys.argv[5]) if len(sys.argv) > 5 else 3_000_000
    tgt_nats = nd(target * LN2_LO)  # conservative: rounded down
    heap = []
    def push(box):
        u = ub_box(S, *box)
        if u is None or u <= tgt_nats:
            return 0
        heapq.heappush(heap, (-u, box)); return 1
    # initial grid
    n = 8
    for i in range(n):
        for j in range(n):
            for k in range(2*n):
                push(((i/n, (i+1)/n), (j/n, (j+1)/n), (-1+k/n, -1+(k+1)/n)))
    count = 0
    while heap and count < maxboxes:
        negu, box = heapq.heappop(heap)
        count += 1
        w = [box[0][1]-box[0][0], box[1][1]-box[1][0], (box[2][1]-box[2][0])/2]
        d = w.index(max(w))
        lo, hi = box[d]; mid = 0.5*(lo+hi)
        for part in ((lo, mid), (mid, hi)):
            b = list(box); b[d] = part; push(tuple(b))
        if count % 200000 == 0:
            print(f"  {count} boxes, {len(heap)} open, worst UB {-heap[0][0]/math.log(2):.6f} bits", flush=True)
    if not heap:
        print(f"CERTIFIED: EGN Thm-2 max <= {target} bits for S=(S12,S13,S23)={S}  ({count} bisections)")
    else:
        print(f"NOT CERTIFIED within {maxboxes} bisections; worst open UB {-heap[0][0]/math.log(2):.6f} bits, {len(heap)} open")

if __name__ == "__main__":
    main()
