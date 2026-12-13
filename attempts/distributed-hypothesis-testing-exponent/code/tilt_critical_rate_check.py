"""Numerical checks for 2026-12-12-claude-opus-5-5-posterior-sharpening-critical-rate.md.

Checks, on explicit finite instances (deterministic seed 20261212):
  (1) the three-point identity
        D(A||Q) - D(P||Q) = D(A||P) + lam*[H_A(Z|Y) - H_P(Z|Y) + D(A_{Z|Y}||P_{Z|Y}|P_Y)]
      for Q = P * P_{Z|Y}^lam * e^{a(x)+b(y)} and random A with A_X=P_X, A_Y=P_Y;
  (2) m_Z := min{ D(A||Q) : A_X=P_X, A_Y=P_Y, H_A(Z|Y) >= H_P(Z|Y) } equals D(P||Q)
      when lam >= 0 and is strictly smaller when lam < 0 (KKT necessity);
  (3) the LLR-class partition of the instance equals the designed Z (classes merge),
      and the SHA threshold with U=Z, H(Z|Y) + D - m_Z, is H(Z|Y) < H(X|Y)
      in the tilt class, while U=X (Watanabe's no-quantization choice) needs more.
Logs are base 2. Convex program solved by scipy SLSQP from several starts.
"""
import numpy as np
from scipy.optimize import minimize

LOG = np.log2
rng = np.random.default_rng(20261212)


def kl(A, B):
    return float(np.sum(A * (LOG(A) - LOG(B))))


def cond_ent(A, z, nz):
    """H_A(Z|Y) for A on X x Y and class map z: X -> {0..nz-1}."""
    AZY = np.zeros((nz, A.shape[1]))
    for x in range(A.shape[0]):
        AZY[z[x]] += A[x]
    AY = A.sum(0)
    return float(-np.sum(AZY * (LOG(AZY) - LOG(AY)[None, :])))


def zy(A, z, nz):
    AZY = np.zeros((nz, A.shape[1]))
    for x in range(A.shape[0]):
        AZY[z[x]] += A[x]
    return AZY


def ipf(T, rx, cy, it=5000):
    T = T.copy()
    for _ in range(it):
        T *= (rx / T.sum(1))[:, None]
        T *= (cy / T.sum(0))[None, :]
    return T


def tilt(P, z, nz, lam, a, b):
    PZY = zy(P, z, nz)
    post = PZY / P.sum(0)[None, :]
    Q = P * np.array([[post[z[x], y] ** lam for y in range(P.shape[1])]
                      for x in range(P.shape[0])]) * np.exp(a[:, None] + b[None, :])
    return Q / Q.sum()


def llr_classes(P, Q, tol=1e-9):
    L = LOG(P / P.sum(1, keepdims=True)) - LOG(Q / Q.sum(1, keepdims=True))
    cls, reps = [], []
    for x in range(P.shape[0]):
        for k, r in enumerate(reps):
            d = L[x] - L[r]
            if np.ptp(d) < tol:
                cls.append(k)
                break
        else:
            reps.append(x)
            cls.append(len(reps) - 1)
    return cls


def m_constrained(P, Q, z, nz, starts=6):
    """min D(A||Q) s.t. A_X=P_X, A_Y=P_Y, H_A(Z|Y) >= H_P(Z|Y)."""
    nx, ny = P.shape
    px, py = P.sum(1), P.sum(0)
    h0 = cond_ent(P, z, nz)
    cons = [{'type': 'eq', 'fun': lambda v: v.reshape(nx, ny).sum(1) - px},
            {'type': 'eq', 'fun': lambda v: v.reshape(nx, ny).sum(0)[:-1] - py[:-1]},
            {'type': 'ineq', 'fun': lambda v: cond_ent(np.clip(v.reshape(nx, ny), 1e-15, 1), z, nz) - h0}]
    best = np.inf
    for s in range(starts):
        T = ipf(rng.random((nx, ny)) + 0.1, px, py) if s else np.outer(px, py)
        r = minimize(lambda v: kl(np.clip(v.reshape(nx, ny), 1e-15, 1), Q), T.ravel(),
                     method='SLSQP', constraints=cons, bounds=[(1e-12, 1)] * (nx * ny),
                     options={'ftol': 1e-14, 'maxiter': 2000})
        if r.success or True:
            A = r.x.reshape(nx, ny)
            feas = (np.abs(A.sum(1) - px).max() < 1e-7 and np.abs(A.sum(0) - py).max() < 1e-7
                    and cond_ent(np.clip(A, 1e-15, 1), z, nz) >= h0 - 1e-8)
            if feas:
                best = min(best, r.fun)
    # P itself is feasible
    return min(best, kl(P, Q))


def instance(lam, seed_shift=0):
    # 4 x 3 null; x=1,2 share a class (Z coarser than X)
    P = rng.random((4, 3)) + 0.2
    P /= P.sum()
    z = [0, 1, 1, 2]
    a = rng.normal(size=4) * 0.5
    b = rng.normal(size=3) * 0.5
    return P, z, 3, tilt(P, z, 3, lam, a, b)


print("== (1) three-point identity ==")
for lam in [0.7, 2.5, -0.6]:
    P, z, nz, Q = instance(lam)
    errs = []
    for _ in range(20):
        A = ipf(rng.random(P.shape) + 0.05, P.sum(1), P.sum(0))
        lhs = kl(A, Q) - kl(P, Q)
        AZY, PZY = zy(A, z, nz), zy(P, z, nz)
        ckl = float(np.sum(AZY * (LOG(AZY / A.sum(0)) - LOG(PZY / P.sum(0)))))
        rhs = kl(A, P) + lam * (cond_ent(A, z, nz) - cond_ent(P, z, nz) + ckl)
        errs.append(abs(lhs - rhs))
    print(f"lam={lam:+.2f}: max |identity error| over 20 random A = {max(errs):.2e}")

print("\n== (2)-(3) constrained minimum m_Z vs D, thresholds ==")
print(" lam   LLR-classes   D(P||Q)    m_Z      D-m_Z     H(Z|Y)    H(X|Y)   thr_Z=H(Z|Y)+D-m_Z  thr_X=H(X|Y)+D-m_X  H(Z)")
xid = [0, 1, 2, 3]
for lam in [0.0, 0.5, 1.0, 3.0, -0.3, -0.8, -2.0]:
    P, z, nz, Q = instance(lam)
    D = kl(P, Q)
    cls = llr_classes(P, Q)
    mZ = m_constrained(P, Q, z, nz)
    mX = m_constrained(P, Q, xid, 4)
    HZY, HXY = cond_ent(P, z, nz), cond_ent(P, xid, 4)
    PZ = zy(P, z, nz).sum(1)
    HZ = float(-np.sum(PZ * LOG(PZ)))
    print(f"{lam:+.1f}  {cls}  {D:.6f}  {mZ:.6f}  {D-mZ:+.2e}  {HZY:.5f}  {HXY:.5f}   {HZY+D-mZ:.5f}             {HXY+D-mX:.5f}          {HZ:.5f}")
