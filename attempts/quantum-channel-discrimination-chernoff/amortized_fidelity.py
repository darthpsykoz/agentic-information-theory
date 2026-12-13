"""Amortized root fidelity of quantum channels as a finite SDP, and the resulting
computable bracket for the adaptive Chernoff exponent.

Reproduces every number in
attempts/quantum-channel-discrimination-chernoff/2026-12-12-claude-opus-5-5-amortized-fidelity-sdp.md

    python3 amortized_fidelity.py          (about 1-2 minutes; numpy, scipy, cvxpy with CLARABEL)

Conventions.  Channels are given by Kraus lists K0 = [K0_k], K1 = [K1_l] (A -> B).
Gamma(X) is the matrix [Tr(K0_k^dag K1_l X)]_{k,l}.  Its trace norm does not depend on
the Kraus representations.  Then (Claim 1 of the attempt)

    F_A(N0,N1) = min_{Tr X = 1, X any complex matrix} ||Gamma(X)||_1   (amortized root fidelity)
    F  (N0,N1) = min_{X density matrix}               ||Gamma(X)||_1   (root channel fidelity)

All exponents use natural logarithms.
"""
import numpy as np, cvxpy as cp
from scipy.optimize import minimize
from scipy.linalg import sqrtm

I2 = np.eye(2); PX = np.array([[0, 1], [1, 0]], dtype=complex)
PY = np.array([[0, -1j], [1j, 0]]); PZ = np.diag([1.0, -1.0]).astype(complex)

def dep(p):  # depolarizing: (1-p) rho + p I/2
    return [np.sqrt(1 - 3 * p / 4) * I2, np.sqrt(p / 4) * PX, np.sqrt(p / 4) * PY, np.sqrt(p / 4) * PZ]

def ad(g):   # amplitude damping
    return [np.array([[1, 0], [0, np.sqrt(1 - g)]], dtype=complex), np.array([[0, np.sqrt(g)], [0, 0]], dtype=complex)]

def deph(q):  # dephasing: (1-q) rho + q Z rho Z
    return [np.sqrt(1 - q) * I2, np.sqrt(q) * PZ]

def zrot(t):  # unitary exp(-i t Z/2)
    return [np.diag([np.exp(-1j * t / 2), np.exp(1j * t / 2)])]

def flagged(ps, Hs):
    """Codex flagged-isometry pair: N_b(rho)=sum_j p_j |j><j| (x) V_bj rho V_bj^dag with
    V_0j=(I,0)^T, V_1j=(H_j, sqrt(I-H_j^dag H_j))^T.  Output = flag (x) C^2 (+) C^2."""
    m = len(ps); K0, K1 = [], []
    for j, (p, H) in enumerate(zip(ps, Hs)):
        e = np.zeros((m, 1)); e[j] = 1
        V0 = np.vstack([I2, np.zeros((2, 2))])
        V1 = np.vstack([H, np.real(sqrtm(I2 - H.conj().T @ H))])
        K0.append(np.sqrt(p) * np.kron(e, V0)); K1.append(np.sqrt(p) * np.kron(e, V1))
    return K0, K1

def gamma_expr(K0, K1, X):
    return cp.bmat([[cp.trace(a.conj().T @ b @ X) for b in K1] for a in K0])

def fid_sdp(K0, K1, states_only):
    d = K0[0].shape[1]
    if states_only:
        X = cp.Variable((d, d), hermitian=True); cons = [cp.trace(X) == 1, X >> 0]
    else:
        X = cp.Variable((d, d), complex=True); cons = [cp.trace(X) == 1]
    pr = cp.Problem(cp.Minimize(cp.normNuc(gamma_expr(K0, K1, X))), cons)
    pr.solve(solver='CLARABEL')
    return pr.value, X.value

def gamma_val(K0, K1, X):
    return np.array([[np.trace(a.conj().T @ b @ X) for b in K1] for a in K0])

def isometry_closed_form(K0, V):
    """F_A(N0,V)^2 = 1/<<I|G^+|I>>, G = sum_k |V^dag K_k>><<V^dag K_k| (Claim 3)."""
    d = V.shape[1]
    A = np.array([(V.conj().T @ K).reshape(-1) for K in K0])   # rows vec(A_k)
    G = A.T @ A.conj()            # sum_k |a_k><a_k|
    c = np.eye(d, dtype=complex).reshape(-1)
    Gp = np.linalg.pinv(G, rcond=1e-12)
    # I in range(G)?
    inrange = np.linalg.norm(G @ Gp @ c - c) < 1e-9
    if not inrange:
        return 0.0, None
    val = np.real(c.conj() @ Gp @ c)
    Xstar = (Gp @ c).reshape(d, d) / val   # the minimiser, conj convention irrelevant for PSD test
    return 1 / np.sqrt(val), Xstar

def choi(K):
    d = K[0].shape[1]
    Phi = np.zeros((d * d, 1), dtype=complex)
    for i in range(d): Phi[i * d + i] = 1
    return sum(np.kron(I2 if d == 2 else np.eye(d), k) @ Phi @ Phi.conj().T @ np.kron(np.eye(d), k).conj().T for k in K)

def geometric_root_fid(KN, KM):
    """Katariya-Wilde Prop. 48: sqrt(Fhat(N,M)) = sup mu s.t. [[G_N, X],[X, G_M]]>=0, X>=0,
    mu I_R <= Tr_B X.  M must have full-rank Choi operator."""
    GN, GM = choi(KN), choi(KM); dB = KN[0].shape[0]; dR = KN[0].shape[1]
    X = cp.Variable((dR * dB, dR * dB), hermitian=True); mu = cp.Variable()
    TrB = cp.partial_trace(X, [dR, dB], axis=1)
    cons = [cp.bmat([[GN, X], [X, GM]]) >> 0, X >> 0, TrB - mu * np.eye(dR) >> 0]
    pr = cp.Problem(cp.Maximize(mu), cons); pr.solve(solver='CLARABEL')
    return pr.value

def mfun(M, f):
    w, U = np.linalg.eigh((M + M.conj().T) / 2); w = np.clip(w, 0, None)
    return (U * f(w)) @ U.conj().T

def chernoff_states(r0, r1):
    def Q(s):
        return np.real(np.trace(mfun(r0, lambda w: np.where(w > 1e-14, w, 0) ** s) @ mfun(r1, lambda w: np.where(w > 1e-14, w, 0) ** (1 - s))))
    res = minimize(lambda v: Q(float(np.clip(v[0], 1e-6, 1 - 1e-6))), [0.5], bounds=[(1e-6, 1 - 1e-6)])
    s_grid = np.linspace(1e-6, 1 - 1e-6, 201)
    qmin = min(min(Q(s) for s in s_grid), res.fun)
    return -np.log(qmin)

def single_letter_chernoff(K0, K1, starts=12, seed=0):
    """max over purified qubit inputs psi_rho of the state Chernoff exponent (achievable by parallel i.i.d.)."""
    G0, G1 = choi(K0), choi(K1)
    def val(b):
        b = np.asarray(b); n = np.linalg.norm(b)
        if n > 1: b = b / n
        rho = 0.5 * (I2 + b[0] * PX + b[1] * PY + b[2] * PZ)
        S = np.kron(sqrtm(rho).T, I2)
        return chernoff_states(S @ G0 @ S.conj().T, S @ G1 @ S.conj().T)
    rng = np.random.default_rng(seed); best = (-1, None)
    for t in range(starts):
        b0 = rng.normal(size=3); b0 *= rng.uniform(0, 1) / np.linalg.norm(b0)
        r = minimize(lambda b: -val(b), b0, method='Nelder-Mead', options={'xatol': 1e-6, 'fatol': 1e-9, 'maxiter': 400})
        if -r.fun > best[0]: best = (-r.fun, r.x)
    for b in ([0, 0, 1], [0, 0, -1], [0, 0, 0]):
        v = val(b)
        if v > best[0]: best = (v, np.array(b, float))
    return best

# ---- Part D: closed form for depolarizing vs amplitude damping (Claim 4) ----
def f_dep_ad(x, p, g):
    """||Gamma(diag(1-x,x))||_1 for N0=dep(p), N1=AD(g); columns of Gamma are orthogonal."""
    a2, b2, t = 1 - 3 * p / 4, p / 4, np.sqrt(1 - g)
    return np.sqrt(a2 * (1 - (1 - t) * x) ** 2 + b2 * (1 - (1 + t) * x) ** 2) + np.sqrt(b2 * 2 * g) * abs(x)

def FA_F_dep_ad(p, g):
    from scipy.optimize import minimize_scalar
    rA = minimize_scalar(lambda x: f_dep_ad(x, p, g), bounds=(-50, 50), method='bounded', options={'xatol': 1e-12})
    rF = minimize_scalar(lambda x: f_dep_ad(x, p, g), bounds=(0, 1), method='bounded', options={'xatol': 1e-12})
    return rA.fun, rA.x, rF.fun, rF.x

def part_D():
    print('\n== Part D: 1-D closed form f(x) for dep(p) vs AD(g) (matches Part A SDP) ==')
    for p in [0.1, 0.3, 0.5]:
        for g in [0.1, 0.3, 0.5, 0.8, 1.0]:
            FA, xA, F, xF = FA_F_dep_ad(p, g)
            print('p=%.1f g=%.1f  F_A=%.6f (x*=%.4f)  F=%.6f (x=%.4f)' % (p, g, FA, xA, F, xF))
    print('fidelity-gap map, # where F_A < F - 1e-9; columns g = 0.05,0.15,...,0.95')
    for p in np.arange(0.05, 1.0, 0.1):
        row = ''.join('#' if (lambda r: r[0] < r[2] - 1e-9)(FA_F_dep_ad(p, g)) else '.' for g in np.arange(0.05, 1.0, 0.1))
        print('  p=%.2f  %s' % (p, row))

import sys
if __name__ == '__main__' and sys.argv[1:] == ['D']:
    part_D(); sys.exit(0)

if __name__ == '__main__':
    np.set_printoptions(precision=5, suppress=True)
    part_D()
    print('== Part A: depolarizing(p) vs amplitude damping(g) ==')
    print('  p    g    F_A      F        sqrtFhat   LB=C1(par)  UB=-2lnF_A  -2lnF   KWgeo=-2ln sqrtFhat')
    for p in [0.1, 0.3, 0.5]:
        for g in [0.1, 0.3, 0.5, 0.8, 1.0]:
            K0, K1 = dep(p), ad(g)
            FA, XA = fid_sdp(K0, K1, False); F, XF = fid_sdp(K0, K1, True)
            # a-posteriori check of the SDP minimiser value
            FA_chk = np.linalg.svd(gamma_val(K0, K1, XA), compute_uv=False).sum()
            fh = geometric_root_fid(K1, K0)   # M = depolarizing (full rank)
            C1, b = single_letter_chernoff(K0, K1)
            print('%4.1f %4.1f  %.5f  %.5f  %.5f    %.5f     %.5f    %.5f   %.5f   diagXA=%s' % (
                p, g, FA, F, fh, C1, -2 * np.log(FA), -2 * np.log(F), -2 * np.log(fh), np.round(np.real(np.diag(XA)), 4)))
            assert abs(FA_chk - FA) < 1e-5 and FA <= F + 1e-6
    print('\n== Part B: closed form for isometric N1 (Claim 3) vs SDP ==')
    for name, K0, V in [('dep(0.3) vs id', dep(0.3), I2), ('deph(0.2) vs Zrot(0.7)', deph(0.2), zrot(0.7)[0]),
                        ('deph(0.05) vs Zrot(2.5)', deph(0.05), zrot(2.5)[0]), ('AD(0.4) vs id', ad(0.4), I2),
                        ('dep(0.3) vs Zrot(1.0)', dep(0.3), zrot(1.0)[0])]:
        FA_cf, Xs = isometry_closed_form(K0, V)
        FA, XA = fid_sdp(K0, [V], False); F, XF = fid_sdp(K0, [V], True)
        psd = None if Xs is None else bool(np.min(np.linalg.eigvalsh((XA + XA.conj().T) / 2)) > -1e-6 and np.linalg.norm(XA - XA.conj().T) < 1e-6)
        print('%-26s F_A(closed)=%.6f F_A(SDP)=%.6f F=%.6f  minimiser PSD: %s   -2lnF_A=%.5f' % (
            name, FA_cf, FA, F, psd, -2 * np.log(FA) if FA > 1e-9 else np.inf))
        print('      X_A =', np.round(XA, 4).tolist())
    print('\n== Part C: codex flagged examples, amortized-fidelity bound is not tight ==')
    for ps, Hs, c2 in [([0.5, 0.5], [np.diag([1, 0.5]), np.diag([1, 0.75])], 1 / 10),
                       ([256 / 257, 1 / 257], [np.diag([1, 0.75]), np.diag([0.0, 1])], 256 / (17 * 257))]:
        K0, K1 = flagged(ps, [h.astype(complex) for h in Hs])
        FA, XA = fid_sdp(K0, K1, False)
        print('F_A=%.6f  -2lnF_A=%.5f  >  -ln c2=%.5f (valid adaptive converse from E z^2 >= c2^n)' % (FA, -2 * np.log(FA), -np.log(c2)))
