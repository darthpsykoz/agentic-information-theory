"""Constant-composition likelihood-sum achievability for E_u(W,R), and the zero-rate window.

Attempt: attempts/undetected-error-exponent-dmc/2026-12-12-claude-opus-5-5-cc-sum-bound.md

All internal quantities are in nats; printed exponents and rates are in BITS.
rho = R ln 2.

For an input law P with output law Q = PW and g(x',y) = ln W(y|x'):

  S_P(lam)   = min_{J in Pi(P,Q)} D(J || P x Q x W^lam)          (entropic OT, Sinkhorn)
  E^cc_P(lam) = lam * E_{PW}[ln W(Y|X)] + S_P(lam)
  E_cc(rho,P) = max_{0<lam<=1} [E^cc_P(lam) - rho] / lam          (Claim 1)
  E_iid(rho,P)= same with Pi(P,Q) replaced by {J : J_Y = Q}        (Claim 2)
             = max_{0<lam<=1} [E_P(lam) - rho]/lam,
               E_P(lam) = -sum_{x,y} P(x)W(y|x) ln sum_x' P(x')(W(y|x')/W(y|x))^lam
  straight-line converse (MDG Eq. (6)): (1 - R/C) F_W.

Zero-rate constants (nats per sqrt(nats)), Claims 3-4:
  upper  sqrt(2) * sigma_cc(P*),  sigma_cc^2 = interaction variance of g under P* x Q*
  lower  sqrt(r_W F_W),  r_W = min_{s,s': W_s != W_s'} min_x Var_{W_x}[ln W(Y|s)/W(Y|s')] / J(s,s'),
         J(s,s') = (D(W_s||W_s') + D(W_s'||W_s))/2
  2026-12-07 constants for comparison: achievability D_max/sqrt2 + sqrt2 B,
         converse (1/4) sqrt(v_W F_W / (2 D_max)).

Run:  python3 cc_likelihood_sum_bound.py            (three example channels)
      python3 cc_likelihood_sum_bound.py --random   (Claim 4 <= Claim 3 on 300 random channels)
           (numpy, scipy; deterministic; ~50 s)
"""
import itertools
import numpy as np
from scipy.optimize import minimize_scalar, minimize

LN2 = np.log(2.0)


def sinkhorn_value(P, Q, K, iters=20000, tol=1e-14):
    """min_{J in Pi(P,Q)} sum J ln(J/K) for K>0 (unnormalised), via log-domain Sinkhorn."""
    lK = np.log(K)
    a = np.zeros(len(P)); b = np.zeros(len(Q))
    lP, lQ = np.log(P), np.log(Q)
    for _ in range(iters):
        a_new = lP - np.logaddexp.reduce(lK + b[None, :], axis=1)
        b_new = lQ - np.logaddexp.reduce(lK + a_new[:, None], axis=0)
        if max(np.max(np.abs(a_new - a)), np.max(np.abs(b_new - b))) < tol:
            a, b = a_new, b_new
            break
        a, b = a_new, b_new
    J = np.exp(lK + a[:, None] + b[None, :])
    return float(np.sum(J * (np.log(J) - lK)))


class Chan:
    def __init__(self, name, W):
        self.name = name
        self.W = np.array(W, dtype=float)
        assert np.all(self.W > 0) and np.allclose(self.W.sum(1), 1)
        self.lW = np.log(self.W)
        X = self.W.shape[0]
        self.D = np.array([[np.sum(self.W[a] * (self.lW[a] - self.lW[b])) for b in range(X)]
                           for a in range(X)])

    # ---------- basic quantities ----------
    def mi(self, P):
        Q = P @ self.W
        return float(np.sum(P[:, None] * self.W * (self.lW - np.log(Q)[None, :])))

    def F(self, P):
        return float(P @ self.D @ P)

    def simplex_max(self, f, grid=60):
        X = self.W.shape[0]
        best, bestP = -np.inf, None
        for c in itertools.product(range(grid + 1), repeat=X - 1):
            if sum(c) > grid:
                continue
            P = np.array(list(c) + [grid - sum(c)], float) / grid
            v = f(P)
            if v > best:
                best, bestP = v, P
        # local refine in softmax coordinates
        def neg(z):
            P = np.exp(z - z.max()); P /= P.sum()
            return -f(P)
        z0 = np.log(np.maximum(bestP, 1e-9))
        r = minimize(neg, z0, method="Nelder-Mead",
                     options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 4000})
        P = np.exp(r.x - r.x.max()); P /= P.sum()
        if -r.fun > best:
            best, bestP = -r.fun, P
        return best, bestP

    # ---------- exponent functions (nats) ----------
    def Ecc_lam(self, P, lam):
        sup = P > 1e-12
        Ps = P[sup] / P[sup].sum()
        Ws, lWs = self.W[sup], self.lW[sup]
        Q = Ps @ Ws
        K = Ps[:, None] * Q[None, :] * Ws ** lam
        S = sinkhorn_value(Ps, Q, K)
        return lam * float(np.sum(Ps[:, None] * Ws * lWs)) + S

    def Eiid_lam(self, P, lam):
        ratio = (self.W[None, :, :] / self.W[:, None, :]) ** lam      # [x, x', y]: (W(y|x')/W(y|x))^lam
        inner = np.einsum("b,abY->aY", P, ratio)
        return -float(np.sum(P[:, None] * self.W * np.log(inner)))

    def _lam_max(self, Efun, P, rho):
        f = lambda lam: -(Efun(P, lam) - rho) / lam
        grid = np.linspace(1e-3, 1.0, 60)
        vals = [f(l) for l in grid]
        k = int(np.argmin(vals))
        lo, hi = grid[max(k - 1, 0)], grid[min(k + 1, len(grid) - 1)]
        if k == 0:
            lo = 1e-6
        r = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-10})
        return -min(r.fun, min(vals))

    def Ecc(self, P, rho):
        return self._lam_max(self.Ecc_lam, P, rho)

    def Eiid(self, P, rho):
        return self._lam_max(self.Eiid_lam, P, rho)

    # ---------- zero-rate constants ----------
    def sigma_cc(self, P):
        Q = P @ self.W
        g = self.lW
        m = P @ g @ Q
        a = g @ Q - m
        b = P @ g - m
        res = g - m - a[:, None] - b[None, :]
        return float(np.sqrt(np.sum(P[:, None] * Q[None, :] * res ** 2)))

    def sigma_iid(self, P):
        Q = P @ self.W
        b = P @ self.lW
        return float(np.sqrt(np.sum(P[:, None] * Q[None, :] * (self.lW - b[None, :]) ** 2)))

    def rW_vW(self):
        X = self.W.shape[0]
        r, v = np.inf, np.inf
        for s in range(X):
            for t in range(X):
                if s == t or np.allclose(self.W[s], self.W[t]):
                    continue
                d = self.lW[s] - self.lW[t]
                vm = min(float(np.sum(self.W[x] * d ** 2) - np.sum(self.W[x] * d) ** 2)
                         for x in range(X))
                Jst = 0.5 * (self.D[s, t] + self.D[t, s])
                r = min(r, vm / Jst)
                v = min(v, vm)
        return r, v


def main():
    chans = [
        Chan("BSC(0.1)", [[0.9, 0.1], [0.1, 0.9]]),
        Chan("BAC(0.1,0.3)", [[0.9, 0.1], [0.3, 0.7]]),
        Chan("ternary T3", [[0.8, 0.1, 0.1], [0.1, 0.7, 0.2], [0.25, 0.25, 0.5]]),
    ]
    for ch in chans:
        C, Pc = ch.simplex_max(ch.mi)
        FW, Ps = ch.simplex_max(ch.F)
        sc, si = ch.sigma_cc(Ps), ch.sigma_iid(Ps)
        r, v = ch.rW_vW()
        Dmax = float(ch.D.max())
        X = ch.W.shape[0]
        B = max(abs(ch.lW[a, y] - ch.lW[b, y]) for a in range(X) for b in range(X)
                for y in range(ch.W.shape[1]))
        print(f"\n=== {ch.name}: C = {C/LN2:.6f} bits, F_W = {FW:.6f} nats "
              f"(= {FW/LN2:.6f} bits) at P* = {np.round(Ps, 6)}")
        print("  zero-rate constants for (F_W - ln2*E_u)/sqrt(rho), nats/sqrt(nats):")
        print(f"    new upper sqrt2*sigma_cc(P*) = {np.sqrt(2)*sc:.5f}   (iid: sqrt2*sigma_iid = {np.sqrt(2)*si:.5f})")
        print(f"    new lower sqrt(r_W F_W)      = {np.sqrt(r*FW):.5f}")
        print(f"    2026-12-07 upper D_max/sqrt2+sqrt2 B = {Dmax/np.sqrt(2)+np.sqrt(2)*B:.5f}")
        print(f"    2026-12-07 lower (1/4)sqrt(v_W F_W/(2 D_max)) = {0.25*np.sqrt(v*FW/(2*Dmax)):.5f}")
        # check the expansion numerically at small rates
        for rho in (1e-4, 1e-5, 1e-6):
            e = ch.Ecc(Ps, rho)
            print(f"    rho={rho:.0e}: (F_P* - E_cc)/sqrt(rho) = {(FW - e)/np.sqrt(rho):.5f}")
        print(f"  {'R/C':>5} {'R':>8} {'E_cc':>8} {'E_iid':>8} {'C-R':>8} {'straight':>8}  (bits; max over P)")
        for frac in (0.01, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99):
            R = frac * C / LN2
            rho = R * LN2
            grid = 24 if X == 2 else 16
            ecc, _ = ch.simplex_max(lambda P: ch.Ecc(P, rho), grid=grid)
            eiid, _ = ch.simplex_max(lambda P: ch.Eiid(P, rho), grid=grid)
            sl = (1 - frac) * FW
            assert ecc >= eiid - 1e-6, "cc must dominate iid"
            assert ecc <= sl + 1e-6, "achievability above a converse: bug"
            assert ecc >= C - rho - 1e-6, "Claim 2(a) violated"
            print(f"  {frac:5.2f} {R:8.5f} {ecc/LN2:8.5f} {eiid/LN2:8.5f} {(C-rho)/LN2:8.5f} {sl/LN2:8.5f}")
    # BSC sanity: E_cc = Telatar's L(delta_GV - p)
    p = 0.1
    ch = chans[0]
    for frac in (0.1, 0.5, 0.9):
        C = np.log(2) + p*np.log(p) + (1-p)*np.log(1-p)
        rho = frac * C
        h = lambda d: -d*np.log(d) - (1-d)*np.log(1-d)
        lo, hi = p, 0.5
        for _ in range(200):
            mid = (lo + hi) / 2
            if np.log(2) - h(mid) > rho: lo = mid
            else: hi = mid
        tel = (lo - p) * np.log((1-p)/p)
        e = ch.Ecc(np.array([0.5, 0.5]), rho)
        print(f"BSC check R/C={frac}: E_cc(uniform) = {e/LN2:.8f} bits, Telatar (d_GV-p)L = {tel/LN2:.8f} bits")
        assert abs(e - tel) < 1e-6




def random_window_check(trials=300, seed=1):
    """Claim 4 lower end <= Claim 3 upper end on random strictly positive channels (|X|,|Y| <= 3)."""
    rng = np.random.default_rng(seed)
    ratios, cc_vs_iid = [], []
    for _ in range(trials):
        X = int(rng.integers(2, 4)); Y = int(rng.integers(2, 4))
        W = rng.dirichlet(np.ones(Y) * 0.7, size=X) + 1e-3
        W /= W.sum(1, keepdims=True)
        ch = Chan("rand", W)
        FW, Ps = ch.simplex_max(ch.F, grid=30)
        up = np.sqrt(2) * ch.sigma_cc(Ps)
        r, _ = ch.rW_vW()
        lo = np.sqrt(r * FW)
        assert lo <= up * (1 + 1e-9), "window inverted: bug in Claim 3 or Claim 4"
        ratios.append(up / lo)
        cc_vs_iid.append(ch.sigma_cc(Ps) / ch.sigma_iid(Ps))
    ratios = np.array(ratios); cc_vs_iid = np.array(cc_vs_iid)
    print(f"random check ({trials} channels): upper/lower min {ratios.min():.4f}, "
          f"median {np.median(ratios):.4f}, max {ratios.max():.4f}; "
          f"sigma_cc/sigma_iid min {cc_vs_iid.min():.4f}, max {cc_vs_iid.max():.4f}")


if __name__ == "__main__":
    import sys
    if "--random" in sys.argv:
        random_window_check()
    else:
        main()
