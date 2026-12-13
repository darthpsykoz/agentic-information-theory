"""Symmetric LTI linear feedback schemes of order m.
User 1: A1 = [[a, r^T],[0, As]], B1, C1;  user 2: A2 = -A1, B2 = -B1, C2 = C1  (sign-flip symmetry).
Rate per user = log2 a (a > 1). For fixed a, minimize stationary power; bisect on a.
"""
import numpy as np, sys
from scipy.linalg import solve_discrete_lyapunov
from scipy.optimize import minimize

def build(theta, a, m):
    k = 0
    r = theta[k:k+m-1]; k += m-1
    As = theta[k:k+(m-1)**2].reshape(m-1, m-1); k += (m-1)**2
    B = theta[k:k+m].reshape(m, 1); k += m
    C = np.concatenate([[1.0], theta[k:k+m-1]]).reshape(1, m)
    A = np.zeros((m, m)); A[0, 0] = a; A[0, 1:] = r; A[1:, 1:] = As
    return A, B, C

def nparams(m): return (m-1) + (m-1)**2 + m + (m-1)

def power(theta, a, m, s):
    A, B, C = build(theta, a, m)
    Ab = np.block([[A, np.zeros((m, m))], [np.zeros((m, m)), -A]])
    Bb = np.block([[B, np.zeros((m, 1))], [np.zeros((m, 1)), -B]])
    Cb = np.block([[C, np.zeros((1, m))], [np.zeros((1, m)), C]])
    H = np.array([[1, s], [s, 1.]])
    F = Ab + Bb@H@Cb
    rF = max(abs(np.linalg.eigvals(F)))
    if rF >= 0.9999:
        return 1e12*(1 + rF)
    if m > 1 and max(abs(np.linalg.eigvals(A[1:, 1:]))) >= 1:
        pass  # extra unstable modes only add rate; fine
    Sig = solve_discrete_lyapunov(F, Bb@Bb.T)
    return float((C@Sig[:m, :m]@C.T)[0, 0])

def min_power(a, m, s, rng, starts=8, x0s=()):
    best = (np.inf, None)
    cands = list(x0s) + [rng.normal(size=nparams(m))*0.5 for _ in range(starts)]
    for x0 in cands:
        try:
            res = minimize(lambda t: np.log(power(t, a, m, s)), x0, method='BFGS', options={'gtol': 1e-10, 'maxiter': 5000})
            res = minimize(lambda t: np.log(power(t, a, m, s)), res.x, method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-14, 'maxiter': 20000, 'adaptive': True})
        except Exception:
            continue
        p = np.exp(res.fun)
        if p < best[0]:
            best = (p, res.x)
    return best

def best_rate(P, s, m, seed=0, starts=8, a_lo=1.0001, a_hi=None):
    rng = np.random.default_rng(seed)
    from claude_opus_slack_audit import lin_best
    R1, g = lin_best(P, s)
    a1 = 2**R1
    # embed 1-tap solution: B[0] = -a g, others ~0
    x1 = np.zeros(nparams(m)); x1[(m-1)+(m-1)**2] = -a1*g
    if m > 1:
        x1[(m-1):(m-1)+(m-1)**2] = np.eye(m-1).ravel()*0.1
    lo, hi = a1*0.999, a1*1.2 if a_hi is None else a_hi
    xs = [x1]
    for it in range(30):
        mid = 0.5*(lo+hi)
        p, x = min_power(mid, m, s, rng, starts, xs)
        if p <= P:
            lo = mid; xs = [x]
        else:
            hi = mid
        if hi - lo < 1e-9*lo: break
    return np.log2(lo), xs[0]

if __name__ == '__main__':
    P = float(sys.argv[1]); s = float(sys.argv[2]); m = int(sys.argv[3]); st = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    from claude_opus_slack_audit import lin_best, outer
    R, x = best_rate(P, s, m, starts=st)
    print(f"P={P} s={s} m={m}: sym-LTI rate/user {R:.7f}; 1-tap {lin_best(P,s)[0]:.7f}; outer {outer(P,s)[0]:.7f}; theta={np.array2string(x, precision=5)}", flush=True)
