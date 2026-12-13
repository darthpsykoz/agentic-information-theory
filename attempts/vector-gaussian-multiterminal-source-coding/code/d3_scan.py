"""General d1=d2=2 scan restricted to the open sum-rate regime D3 of Wang-Chen 2013.
For random (Sigma, D1, D2) in D3: Gaussian BT sum-rate optimum (DCA multistart),
best lifting margin eps over KKT multipliers and block-diagonal G (SDP), and the
Wang-Chen 2014 Thm 5 bound at Z=(0.99G)^{-1}-P)^{-1}.  Usage: python3 d3_scan.py SEED N"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bt_sumrate import *; from lifting import *
rng = np.random.default_rng(int(sys.argv[1]))
d1 = 2
N = int(sys.argv[2])
for trial in range(N):
    G = rng.standard_normal((4, 4)); S = G @ G.T + 0.1*np.eye(4)
    def rD(Skk):
        Q = np.linalg.qr(rng.standard_normal((2,2)))[0]
        lam = rng.uniform(0.02, 1.0, 2)
        Sh = np.linalg.cholesky(Skk)
        return Sh @ Q @ np.diag(lam) @ Q.T @ Sh.T
    D1 = rD(S[:2,:2]); D2 = rD(S[2:,2:])
    cl = classify(S, d1, D1, D2)
    if cl != 'D3': continue
    res = bt_sumrate(S, d1, D1, D2, starts=6, rng=rng)
    B, f = res
    eps, L, M, Gm = lifting(S, d1, D1, D2, B)
    wc = None
    if eps is not None and eps > 1e-6:
        try:
            wc = wc_bound(S, d1, D1, D2, Z_from_G(S, B, 0.99*Gm))
        except Exception as e:
            wc = 'err'
    eb = [np.linalg.eigvalsh(B[:2,:2]).min(), np.linalg.eigvalsh(B[2:,2:]).min()]
    A=np.linalg.inv(S); S11=S[:2,:2];S22=S[2:,2:]
    r = np.linalg.norm(np.linalg.inv(np.linalg.cholesky(S11))@S[:2,2:]@np.linalg.inv(np.linalg.cholesky(S22)).T,2)
    print(trial, cl, "r=%.3f"%r, f"f={f:.6f}", "eps=%s"%eps, f"wc={wc}", "minEigB=%.1e %.1e" % tuple(eb), flush=True)
