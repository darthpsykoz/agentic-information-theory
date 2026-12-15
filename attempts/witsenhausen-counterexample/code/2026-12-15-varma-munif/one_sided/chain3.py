"""Certified lower bound with a three-point window told to the SECOND controller only  (sigma = 5, k = 1/5).

Usage:  python3 chain3.py TABLE.npy NCELLS OUT.json [TABLE2.npy]
        (with a second table the entrywise minimum of the two is used and their largest difference is reported)

Pattern nu = q d_0 + (1-2q) d_Delta + q d_{2 Delta},  q = 127/500,  Delta = 129/32,  grid step h = 1/32.
For a residue s in a cell [s_a, s_b] of [0, Delta), the chain points are x_r = s + r Delta, r = -5..4 (the "core").
With w_r <= min over the cell of phi_sigma(x_r) and window masses mu_n >= 0 (n = -5..2) such that
        q mu_r + (1-2q) mu_{r-1} + q mu_{r-2} <= w_r          (packing; checked in ball arithmetic),
every policy f satisfies, for each s in the cell,
   [cost density at s]  >=  C(e) := sum_r w_r k^2 e_r^2 + sum_n mu_n M(Delta + e_{n+1} - e_n, Delta + e_{n+2} - e_{n+1}),
with e_r = f(x_r) - x_r and M the three-point error (the window is known to the second controller only).
Steps per cell:
  (1) an upper bound U of min C from reference configurations (errors M evaluated from above);
  (2) ranges: a minimiser has e_r^2 <= min(U, 2 S_r)/(k^2 w_r),  S_r = sum of mu_n over windows containing r   (lemma in the paper);
  (3) exact minimum V of C over e in (h Z)^10 within the ranges, by dynamic programming on the certified table
      (entries with a gap beyond 10 are replaced by 0, a valid lower bound);
  (4) discretisation gap eps = (h^2/4)(k^2 W + mu_tot c2(U/mu_tot)) + (h^3/24) mu_tot K(U/mu_tot, h),  W = sum_r w_r;
  (5) contribution (Delta/NCELLS) * (V - eps).
"""
import json, struct, subprocess, sys, time
import numpy as np
from scipy.optimize import linprog
from flint import arb, acb, fmpq, ctx

ctx.prec = 100
QW = fmpq(127, 500); Q3 = [QW, 1 - 2*QW, QW]; HINV = 32; D0 = 129; G = 320
DELTA = fmpq(D0, HINV); K_COST = fmpq(1, 5); SIGMA = fmpq(5); R_LO, R_HI = -5, 4; P = R_HI - R_LO + 1
UNIT = 10**18; TC = 12


def B(q):
    return arb(q.p)/arb(q.q)


def phi_lower(x_q):
    s = B(SIGMA); v = (-(B(x_q)*B(x_q))/(2*s*s)).exp()/(s*(2*arb.pi()).sqrt())
    return arb(v.lower())


def M_upper(i, j):
    """rigorous upper bound of M at gaps (i h, j h): atom form, tails beyond the range are < 1e-25"""
    g1, g2 = fmpq(i, HINV), fmpq(j, HINV)
    p = [acb(B(x)) for x in Q3]; D = [acb(0), acb(B(g1)), acb(B(g1 + g2))]
    def f(y, _):
        e = [p[t]*(-(y - D[t])*(y - D[t])/2).exp() for t in range(3)]
        den = e[0] + e[1] + e[2]; g = (e[1]*D[1] + e[2]*D[2])/den
        return e[0]*g*g + e[1]*(D[1] - g)*(D[1] - g) + e[2]*(D[2] - g)*(D[2] - g)
    lo = min(fmpq(0), g1, g1 + g2); hi = max(fmpq(0), g1, g1 + g2)
    I = acb.integral(f, acb(B(lo) - TC), acb(B(hi) + TC), abs_tol=1e-14, rel_tol=1e-14).real/(2*arb.pi()).sqrt()
    return arb((I + arb("1e-25")).upper())


def eps_upper(h, k, W, mutot, mbar):
    s = 3*h/2; sc = acb(s)
    def mom(poly):
        f = lambda n, _: (2*sc*n - n*n/2).exp()*poly(n + sc)*poly(n + sc)
        return (2*acb.integral(f, 0, 40, abs_tol=1e-30, rel_tol=1e-30).real/(2*arb.pi()).sqrt() + arb("1e-100")).sqrt()
    A2 = mom(lambda u: u*u + 1); B2 = mom(lambda u: u*u*u + 3*u)
    assert mbar < 3
    c2 = 1 - 2*mbar + arb(105).root(3)*mbar.root(3)*mbar.root(3)
    r4 = 2*arb(3).root(4) + s
    Kc = 6*(mbar.sqrt() + s)*A2 + r4*r4*B2
    return arb((h*h/4*(k*k*W + mutot*c2) + h*h*h/24*mutot*Kc).upper())


def cell_data(c, nc):
    """weights (lower bounds) and packing masses for cell c; the packing is verified exactly"""
    sa, sb = fmpq(c, nc)*DELTA, fmpq(c + 1, nc)*DELTA
    w = []
    for r in range(R_LO, R_HI + 1):
        lo, hi = phi_lower(sa + r*DELTA), phi_lower(sb + r*DELTA)
        w.append(lo if lo < hi else hi)                        # phi_sigma is unimodal: minimum at an end of the cell
    wf = np.array([float(x) for x in w]); qf = [float(x.p)/float(x.q) for x in Q3]
    nwin = P - 2; A = np.zeros((P, nwin))
    for n in range(nwin):
        for i in range(3):
            A[n + i, n] = qf[i]*wf[n]/wf[n + i]                # variables mu_n = wf[n] * z_n
    res = linprog(-wf[:nwin]/wf.max(), A_ub=A, b_ub=np.ones(P), bounds=(0, None), method="highs"); assert res.status == 0
    mu = np.maximum(res.x, 0)*wf[:nwin]
    load = np.zeros(P)
    for i in range(3):
        load[i:i + nwin] += qf[i]*mu
    mu = mu/max(1.0, np.max(load/wf))*(1 - 1e-9)
    mu_int = [int(np.floor(v*UNIT)) for v in mu]
    for a in range(P):                                         # exact check of the packing inequalities
        ld = fmpq(0)
        for i in range(3):
            if 0 <= a - i < nwin:
                ld += Q3[i]*mu_int[a - i]
        assert B(ld)/UNIT <= w[a], "packing violated"
    return w, mu_int


def config_cost_upper(path, w, mu_int, Mup):
    """upper bound of C at the grid configuration path (offsets in units of h)"""
    k, h = B(K_COST), arb(1)/HINV; tot = arb(0)
    for p in range(P):
        tot += arb(w[p].upper())*k*k*h*h*path[p]*path[p]
    for n in range(P - 2):
        key = (D0 + path[n + 1] - path[n], D0 + path[n + 2] - path[n + 1])
        if key not in Mup:
            Mup[key] = M_upper(*key)
        tot += arb(mu_int[n])/UNIT*Mup[key]
    return arb(tot.upper())


def write_cells(fname, cells):
    with open(fname, "wb") as f:
        f.write(struct.pack("<4i", len(cells), P, D0, G))
        for c, mu, J in cells:
            f.write(np.asarray(c, "<f8").tobytes()); f.write(np.asarray(mu, "<f8").tobytes()); f.write(np.asarray(J, "<i4").tobytes())


def run_dp(cells, tag, table_tag):
    write_cells("cells_%s.bin" % tag, cells)
    subprocess.run(["./dp3", "table_%s.bin" % table_tag, "cells_%s.bin" % tag, "out_%s.txt" % tag], check=True)
    out = []
    for l in open("out_%s.txt" % tag):
        t = l.split(); out.append((float(t[1]), int(t[2]), [int(v) for v in t[3:]]))
    return out


if __name__ == "__main__":
    tfile, nc, outf = sys.argv[1], int(sys.argv[2]), sys.argv[3]; t0 = time.time(); tag = "n%d" % nc
    T = np.load(tfile); assert T.shape == (2*G + 1, 2*G + 1) and T.min() >= 0
    if len(sys.argv) > 4:
        T2 = np.load(sys.argv[4]); print("two tables: largest entrywise difference %.2e" % (np.abs(T - T2).max()/1e15)); T = np.minimum(T, T2)
    (T.astype(np.float64)/1e15*(1 - 1e-13)).astype("<f8").tofile("table_%s.bin" % tag)
    k, h = B(K_COST), arb(1)/HINV; kf, hf = 0.2, 1/HINV
    data = [cell_data(c, nc) for c in range(nc)]
    print("cells prepared and packings verified: %d  (%.0fs)" % (nc, time.time() - t0), flush=True)
    def to_c(w, mu_int, J):
        cco = [float(x)*(1 - 1e-15)*kf*kf*hf*hf*(1 - 1e-15) for x in w]
        return (cco, [m/UNIT*(1 - 1e-15) for m in mu_int], J)
    # reference configurations (not trusted): dynamic programme with heuristic ranges on a sample of cells
    sample = sorted(set(int(round(t)) for t in np.linspace(0, nc - 1, min(nc, 24))))
    refs = [r[2] for r in run_dp([to_c(data[c][0], data[c][1], [6*HINV]*P) for c in sample], tag + "_ref", tag)]
    Mup = {}; cells = []; U = []; Jmax = 0
    for c in range(nc):
        w, mu_int = data[c]
        Uc = None
        for path in refs:
            v = config_cost_upper(path, w, mu_int, Mup); Uc = v if Uc is None or v < Uc else Uc
        U.append(Uc); J = []
        for p in range(P):
            S = arb(sum(mu_int[n] for n in range(max(0, p - 2), min(P - 3, p) + 1)))/UNIT
            num = Uc if Uc < 2*S else 2*S                      # e_p^2 <= min(U, 2 S_p)/(k^2 w_p)
            R = (num/(k*k*w[p])).sqrt()
            Jp = int((R*HINV).upper().ceil().unique_fmpz()) + 1 if S > 0 else 0
            J.append(Jp); Jmax = max(Jmax, Jp)
        cells.append(to_c(w, mu_int, J))
    print("ranges computed (largest: %d grid steps = %.2f), %d reference errors evaluated  (%.0fs)" % (Jmax, Jmax/HINV, len(Mup), time.time() - t0), flush=True)
    res = run_dp(cells, tag, tag)
    print("dynamic programmes done  (%.0fs)" % (time.time() - t0), flush=True)
    total = arb(0); cov = arb(0); nfar = 0; eps_tot = arb(0); vsum = arb(0)
    for c in range(nc):
        w, mu_int = data[c]; V, far, path = res[c]; nfar += far
        W = sum((arb(x.upper()) for x in w), arb(0)); mutot = arb(sum(mu_int))/UNIT
        assert arb(V)*(1 - arb("1e-12")) <= U[c]               # consistency: the certified minimum is below the upper bound
        e = eps_upper(h, k, W, mutot, U[c]/mutot)
        Lc = arb(V)*(1 - arb("1e-12")) - e
        total += B(DELTA)/nc*Lc; cov += B(DELTA)/nc*mutot; eps_tot += B(DELTA)/nc*e; vsum += B(DELTA)/nc*arb(V)
    out = {"ncells": nc, "bound": total.lower().str(12, radius=False), "grid_value": vsum.str(12, radius=False), "gap": eps_tot.upper().str(8, radius=False),
           "covered_mass": cov.lower().str(10, radius=False), "cells_using_far_entries": nfar, "Jmax": Jmax, "seconds": time.time() - t0}
    json.dump(out, open(outf, "w"), indent=1)
    print("grid value %s, total gap %s, covered mass %s, cells whose minimiser uses a far entry: %d" % (out["grid_value"], out["gap"], out["covered_mass"], nfar))
    print("second-controller-only three-point bound:  J* >= %s    (%.0fs)" % (out["bound"], time.time() - t0))
