"""Referee check (2026-12-14) of Claims 2 and 4 of 2026-12-13-claude-opus-5-5-squashing-barrier.md.
Independent re-implementation (xxpp ordering, own dilation and entropy routine); it shares
with gaussian_squash.py only the parametrization of the stored squashing unitaries, which
is re-coded here so that the stored optima can be re-evaluated.

 (1) DSW18 closed form (arXiv:1801.08102v3, Eqs. (174)-(178)) vs f_W(tau_N), W = DSW
     balanced squashing, N = 1e6.
 (2) Re-evaluation of the stored 'best' squashings in gaussian_squash_results.json.
 (3) Stress test of Lemma 1 (Claim 2): random Gaussian squashing unitaries W (not phase
     covariant) and random Gaussian inputs with CM <= (2N+1) I; checks f_W(rho) <= f_W(tau_N)
     and N -> f_W(tau_N) nondecreasing.
 (4) Random-squashing sanity sample near threshold: does any random W beat U?
Double precision; this is numerical evidence only.
Run: python3 referee_squash.py   (numpy, scipy; ~1 min)
"""
import json, os
import numpy as np
from scipy.linalg import expm, eigh

rng = np.random.default_rng(20261214)
LN2 = np.log(2.0)

def Omega(n):
    return np.block([[np.zeros((n, n)), np.eye(n)], [-np.eye(n), np.zeros((n, n))]])

def gfun(nu):  # entropy (bits) of a thermal mode with symplectic eigenvalue nu (vacuum = 1)
    if nu < 1 + 1e-12:
        return 0.0
    a, b = (nu + 1) / 2, (nu - 1) / 2
    return (a * np.log(a) - b * np.log(b)) / LN2

def entropy(V):
    n = V.shape[0] // 2
    w, U = eigh(V)
    if w.min() <= 0:
        raise ValueError("not positive")
    R = U @ np.diag(np.sqrt(w)) @ U.T
    M = R @ Omega(n) @ R                       # real antisymmetric, eigenvalues +-i nu_k
    nus = np.sort(np.abs(np.linalg.eigvals(M).imag))[::2]
    if nus.min() < 1 - 1e-6:
        raise ValueError("unphysical")
    return sum(gfun(v) for v in nus)

def idx(modes, n):
    return [m for m in modes] + [n + m for m in modes]

def sub(V, modes):
    n = V.shape[0] // 2
    I = idx(modes, n)
    return V[np.ix_(I, I)]

def bs(n, i, j, T):
    S = np.eye(2 * n); c, s = np.sqrt(T), np.sqrt(1 - T)
    for o in (0, n):
        S[o + i, o + i] = c; S[o + i, o + j] = s; S[o + j, o + i] = -s; S[o + j, o + j] = c
    return S

def sq2(n, i, j, G):
    S = np.eye(2 * n); c, s = np.sqrt(G), np.sqrt(G - 1)
    S[i, i] = c; S[i, j] = s; S[j, i] = s; S[j, j] = c                  # x quadratures
    S[n + i, n + i] = c; S[n + i, n + j] = -s; S[n + j, n + i] = -s; S[n + j, n + j] = c
    return S

def sq1(n, i, r):
    S = np.eye(2 * n); S[i, i] = np.exp(-r); S[n + i, n + i] = np.exp(r); return S

def rot(n, i, th):
    S = np.eye(2 * n); c, s = np.cos(th), np.sin(th)
    S[i, i] = c; S[i, n + i] = s; S[n + i, i] = -s; S[n + i, n + i] = c; return S

# modes: 0 = A (purification), 1 = A'->B, 2 = amplifier idler, 3 = loss env output, 4,5 = ancillas
NM = 6

def joint_cm(eta, NB, gamma_in, Ssq):
    """Pure joint state of A B E1 E2 anc1 anc2 for input CM gamma_in (single mode, purified)."""
    T = eta - (1 - eta) * NB; G = eta / T
    # Gaussian purification of gamma_in: gamma_in = S diag(nu,nu) S^T, nu = sqrt(det)
    nu = np.sqrt(np.linalg.det(gamma_in))
    Sloc = np.linalg.cholesky(gamma_in / nu)   # any S with S S^T = gamma/nu, det 1 -> symplectic for 1 mode
    V = np.eye(2 * NM)
    r = np.arccosh(nu) / 2 if nu > 1 else 0.0
    V = sq2(NM, 0, 1, np.cosh(r) ** 2) @ V @ sq2(NM, 0, 1, np.cosh(r) ** 2).T  # TMSV, local CM = nu
    Sl = np.eye(2 * NM); Sl[np.ix_([1, NM + 1], [1, NM + 1])] = Sloc
    S = bs(NM, 1, 3, T) @ sq2(NM, 1, 2, G) @ Sl
    V = S @ V @ S.T
    St = np.eye(2 * NM); I = idx([2, 3, 4, 5], NM); St[np.ix_(I, I)] = Ssq
    return St @ V @ St.T

def fval(eta, NB, gamma_in, Ssq, m):
    V = joint_cm(eta, NB, gamma_in, Ssq)
    Ep = list(range(2, 2 + m))
    return 0.5 * (entropy(sub(V, [0] + Ep)) + entropy(sub(V, [1] + Ep))
                  - entropy(sub(V, Ep)) - entropy(sub(V, [0, 1] + Ep)))

def thermal(N):
    return (2 * N + 1) * np.eye(2)

def S_dsw():   # local 4-mode (E1,E2,anc1,anc2): 50:50 BS on (E1,anc1) and (E2,anc2)
    return bs(4, 0, 2, 0.5) @ bs(4, 1, 3, 0.5)

def dsw178(eta, NB):
    T = eta - (1 - eta) * NB; G = eta / T
    return ((1 - T**2) * G * np.log2((1 + T) / (1 - T)) - (G**2 - 1) * T * np.log2((G + 1) / (G - 1))) / (1 - G**2 * T**2)

def U(eta, NB):
    return -np.log2((1 - eta) * eta**NB) - ((NB + 1) * np.log2(NB + 1) - (NB * np.log2(NB) if NB > 0 else 0))

# --- re-coding of the attempt's parametrization (xpxp ordering) -> xxpp
def their_symp(p, n=4):
    Om = np.kron(np.eye(n), np.array([[0., 1.], [-1., 0.]]))
    H = np.zeros((2 * n, 2 * n)); iu = np.triu_indices(2 * n); H[iu] = p
    H = H + H.T - np.diag(np.diag(H))
    return expm(Om @ H)

def their_dsw():
    def bsx(T):
        a, b = np.sqrt(T), np.sqrt(1 - T); I2 = np.eye(2)
        return np.block([[a * I2, b * I2], [-b * I2, a * I2]])
    def emb(S2, i, j, n=4):
        S = np.eye(2 * n); ii = [2 * i, 2 * i + 1, 2 * j, 2 * j + 1]; S[np.ix_(ii, ii)] = S2; return S
    return emb(bsx(.5), 0, 2) @ emb(bsx(.5), 1, 3)

P = [0, 2, 4, 6, 1, 3, 5, 7]   # xpxp index of (x0..x3, p0..p3)
def to_xxpp(S):
    return S[np.ix_(P, P)]

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    print("(1) DSW closed form (178) vs independent f_W(tau_1e6), W = balanced squashing")
    for eta, NB in [(0.7, 1.0), (0.5, 0.9), (0.9, 5.0), (0.3, 0.1)]:
        num = fval(eta, NB, thermal(1e6), S_dsw(), 2)
        print(f"    eta={eta} NB={NB}: numeric={num:.7f} formula={dsw178(eta, NB):.7f} U={U(eta, NB):.7f}")
        assert abs(num - dsw178(eta, NB)) < 1e-5
    assert np.allclose(to_xxpp(their_dsw()), S_dsw())

    print("(2) re-evaluate stored optima (N = 1e5) with the independent code")
    res = json.load(open(os.path.join(here, "gaussian_squash_results.json")))
    for k, r in res.items():
        S = to_xxpp(their_dsw() @ their_symp(np.array(r["params"])))
        Om4 = Omega(4); symp_err = np.abs(S @ Om4 @ S.T - Om4).max()
        try:
            v = fval(r["eta"], r["NB"], thermal(1e5), S, r["m"])
        except ValueError as e:
            v = float('nan')
        print(f"    {k}: stored best={r['best']:.6f} referee={v:.6f} U={r['U']:.6f} "
              f"ratio={v / r['U']:.3f} symplectic-err={symp_err:.1e}")

    print("(3) Lemma 1 stress test: random W (36-parameter Gaussian unitary), random inputs")
    worst_dom, worst_mono, ntest = -np.inf, -np.inf, 0
    for trial in range(40):
        eta = rng.uniform(0.2, 0.95); NB = rng.uniform(0.05, 0.95) * eta / (1 - eta)
        H = rng.normal(scale=0.4, size=(8, 8)); H = (H + H.T) / 2
        W = expm(Omega(4) @ H); m = int(rng.integers(1, 4))
        N = rng.uniform(0.5, 5.0)
        try:
            fN = fval(eta, NB, thermal(N), W, m)
            # monotonicity in N
            f2 = fval(eta, NB, thermal(2 * N + 1), W, m)
            worst_mono = max(worst_mono, fN - f2)
            for _ in range(5):
                # random Gaussian input with CM <= (2N+1) I: rotated squeezed thermal
                lam_max = 2 * N + 1
                r = rng.uniform(0, 0.5 * np.log(lam_max))
                nu = rng.uniform(1, lam_max * np.exp(-2 * r))
                Ssq = rot(1, 0, rng.uniform(0, np.pi)) @ sq1(1, 0, r)
                gam = nu * Ssq @ Ssq.T
                assert np.linalg.eigvalsh(thermal(N) - gam).min() >= -1e-12
                fr = fval(eta, NB, gam, W, m)
                worst_dom = max(worst_dom, fr - fN); ntest += 1
        except ValueError:
            continue
    print(f"    {ntest} (W,rho) pairs: max f_W(rho) - f_W(tau_N) = {worst_dom:.3e} (should be <= 0)")
    print(f"    max f_W(tau_N) - f_W(tau_(2N+1)) = {worst_mono:.3e} (should be <= 0)")

    print("(4) random squashings near threshold (eta=0.5, t=0.1, N=1e4): min ratio to U")
    eta, NB = 0.5, 0.9
    best = np.inf
    for trial in range(300):
        H = rng.normal(scale=0.3, size=(8, 8)); H = (H + H.T) / 2
        W = S_dsw() @ expm(Omega(4) @ H)
        try:
            best = min(best, fval(eta, NB, thermal(1e4), W, 2))
        except ValueError:
            pass
    print(f"    best random-W value = {best:.6f}, U = {U(eta, NB):.6f}, ratio = {best / U(eta, NB):.3f}")
