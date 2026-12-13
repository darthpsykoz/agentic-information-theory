# PPT relative entropy of entanglement (bits) for qudit Bell-diagonal states, one and two copies,
# comparing r⊗r with r⊗conj(r) across the grouped cut A1A2:B1B2.
# Reduction: the Weyl twirl (W⊗conj W per copy) is a mixture of local unitaries, preserves PPT,
# and fixes Bell-diagonal targets, so the optimal PPT state may be taken Bell-diagonal; the
# objective is then the classical KL divergence of Bell weights (convex, solved by CLARABEL).
# Usage: python3 bell_diag_conj_ppt.py [seed]
import sys
import numpy as np
import cvxpy as cp

d = 3
w = np.exp(2j * np.pi / d)
X = np.roll(np.eye(d), 1, axis=0)
Z = np.diag([w ** k for k in range(d)])
phi = np.eye(d).reshape(d * d) / np.sqrt(d)
labels = [(a, b) for a in range(d) for b in range(d)]


def weyl(a, b):
    return np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)


bell = [np.kron(weyl(a, b), np.eye(d)) @ phi for (a, b) in labels]


def proj(v):
    return np.outer(v, v.conj())


def pt_second(M, dA, dB):
    T = M.reshape(dA, dB, dA, dB)
    return T.transpose(0, 3, 2, 1).reshape(dA * dB, dA * dB)


def bell_probs(rho):
    return np.array([np.real(v.conj() @ rho @ v) for v in bell])


def ree_ppt(p, ops):
    q = cp.Variable(len(p), nonneg=True)
    S = sum(q[i] * ops[i] for i in range(len(p)))
    supp = p > 1e-15
    obj = cp.sum(cp.multiply(p[supp], np.log(p[supp]))) - cp.sum(cp.multiply(p[supp], cp.log(q[supp])))
    pr = cp.Problem(cp.Minimize(obj), [cp.sum(q) == 1, S >> 0])
    pr.solve(solver=cp.CLARABEL)
    return pr.value / np.log(2)


P1 = [proj(v) for v in bell]
ops1 = [pt_second(P, d, d) for P in P1]


def reorder(M):  # A1 B1 A2 B2 -> A1 A2 B1 B2
    T = M.reshape(d, d, d, d, d, d, d, d)
    return T.transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(d ** 4, d ** 4)


ops2 = [pt_second(reorder(np.kron(P1[i], P1[j])), d * d, d * d)
        for i in range(d * d) for j in range(d * d)]


def run(p):
    rho = sum(p[i] * P1[i] for i in range(d * d))
    pc = bell_probs(rho.conj())
    e1 = ree_ppt(p, ops1)
    e2 = ree_ppt(np.kron(p, p), ops2)
    e2c = ree_ppt(np.kron(p, pc), ops2)
    return e1, e2, e2c, pc


def entropy_bits(p):
    return -sum(x * np.log2(x) for x in p if x > 1e-15)


def sweep(seed, n, lo=0.34, hi=0.5):
    # random Bell weights with p_00 in [lo, hi]; prints hashing value log d - H(p) too
    rng = np.random.default_rng(seed)
    for _ in range(n):
        p00 = rng.uniform(lo, hi)
        v = rng.dirichlet(np.ones(d * d - 1) * 0.4)
        p = np.concatenate([[p00], (1 - p00) * v])
        e1, e2, e2c, pc = run(p)
        print(f"p={np.round(p, 3)} hash={np.log2(d) - entropy_bits(p):+.4f} E1={e1:.5f} "
              f"2E1={2*e1:.5f} E(rr)={e2:.5f} E(r,conj r)={e2c:.5f} diff={e2-e2c:+.2e}", flush=True)


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "sweep":
    import warnings
    warnings.filterwarnings("ignore")
    sweep(int(sys.argv[2]), int(sys.argv[3]))
    sys.exit(0)

if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    tests = [np.array([0.7, 0.3, 0, 0, 0, 0, 0, 0, 0]),
             np.array([0.6, 0.25, 0, 0.15, 0, 0, 0, 0, 0]),
             np.array([0.5, 0.3, 0, 0, 0.2, 0, 0, 0, 0])]
    for _ in range(3):
        v = rng.dirichlet(np.ones(9) * 0.3)
        tests.append(0.6 * np.eye(9)[0] + 0.4 * v)
    for p in tests:
        e1, e2, e2c, pc = run(p)
        print("p =", np.round(p, 3), " conj p =", np.round(pc, 3))
        print(f"  E_PPT(r)={e1:.6f}  2E_PPT(r)={2*e1:.6f}  E_PPT(r⊗r)={e2:.6f}  "
              f"E_PPT(r⊗conj r)={e2c:.6f}  diff={e2-e2c:+.2e}", flush=True)
