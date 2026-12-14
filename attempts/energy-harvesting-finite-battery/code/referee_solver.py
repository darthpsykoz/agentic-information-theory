"""Independent float64 solver for the unit-battery binary EH timing channel (referee code).

Written from scratch by the referee (2026-12-14); it does not reuse the attempt's script or
certificate.  Floating point is used ONLY to find candidate flows; rigorous bounds are produced
by referee_certify.py with ball arithmetic (python-flint / Arb).

Timing model (strict causality, "transmit first", Tutuncuoglu et al. 2017 eqs. (1), (9)):
after a transmitted one (or after a reset), the earliest slot at which the next one is feasible
is G >= 1 with Pr(G > t) = r^t, r = 1 - q.  A schedule is a set of attempt times; the one is
sent at the first attempt >= G.  Consecutive attempts i < j (0 adjoined) put conditional output
mass r^i - r^j at j.  A random schedule is a unit flow on the DAG of attempt times.

* ResetProgram(q, L) (lower route; = lower Q-graph of Shemuel-Sabag-Permuter with |Q| = L):
  attempts in [1, L], forced attempt at L; if it fails (prob r^L for every schedule) the battery
  is empty, exactly as after a one, and the encoder restarts.  The receiver sees L zeros and
  restarts too.  Rate = [H(Z) - H(Z|S)] / E[duration], duration = Z or L on failure.
  This is a physical strategy, so its rate is <= C(q).
* BoostedProgram(q, N) (upper route; = upper Q-graph, |Q| = N + 1): energy forced available at
  slot m = N + 1.  For fixed x maximise F(x) = I(S;Z) - x E l(Z) - s ln(1 - e^{-x}) over prefix
  schedules in [1, N] (Z = * if no one by N, l(*) = m, s = Pr(Z = *)); b_N is the zero of
  max F.  b_N >= C(q) because the clipped encoder can simulate the true G.

All quantities in nats.
"""

import math

import numpy as np
import scipy.optimize as so
import scipy.sparse as sp


class _FlowProgram:
    """Common machinery: edges (I, J, w), node count n_nodes, sink = last node."""

    def _build(self):
        E = len(self.w)
        self.E = E
        self.lw = np.log(self.w)
        n_out = self.n_out  # number of distinct output symbols (index = J)
        self.A = sp.csr_matrix((self.w, (self.J, np.arange(E))), shape=(n_out, E))
        rows, cols, vals = [], [], []
        for e, (i, j) in enumerate(zip(self.I, self.J)):
            rows.append(i), cols.append(e), vals.append(1.0)
            if j < self.sink:
                rows.append(j), cols.append(e), vals.append(-1.0)
        self.B = sp.csr_matrix((vals, (rows, cols)), shape=(self.sink, E))
        self.b = np.zeros(self.sink)
        self.b[0] = 1.0

    def uniform_flow(self):
        P = np.zeros(self.E)
        for i in range(self.sink):
            s = self.I == i
            P[s] = 1.0 / s.sum()
        return self.flows(P)

    def flows(self, P):
        rho = np.zeros(self.sink + 1)
        rho[0] = 1.0
        flow = np.zeros_like(P)
        for i in range(self.sink):
            s = self.I == i
            flow[s] = rho[i] * P[s]
            np.add.at(rho, np.minimum(self.J[s], self.sink), flow[s])
        return flow

    def transitions(self, flow):
        flow = np.maximum(flow, 0.0)
        out = np.zeros(self.sink)
        np.add.at(out, self.I, flow)
        return flow / out[self.I]

    def maximise(self, lin, pi0):
        A = self.A

        def f(pi):
            p = np.maximum(A @ pi, 1e-300)
            return (p * np.log(p)).sum() - lin @ pi

        def g(pi):
            p = np.maximum(A @ pi, 1e-300)
            return A.T @ (np.log(p) + 1.0) - lin

        def h(pi):
            p = np.maximum(A @ pi, 1e-300)
            return A.T @ sp.diags(1.0 / p) @ A

        res = so.minimize(
            f, pi0, jac=g, hess=h, method="trust-constr",
            constraints=[so.LinearConstraint(self.B, self.b, self.b)],
            bounds=so.Bounds(0.0, np.inf),
            options=dict(gtol=1e-15, xtol=1e-17, maxiter=4000),
        )
        # project back onto the flow polytope exactly by re-propagating transitions
        return self.flows(self.transitions(res.x))


class ResetProgram(_FlowProgram):
    def __init__(self, q, L):
        self.q, self.r, self.L = q, 1.0 - q, L
        self.I, self.J = np.triu_indices(L + 1, k=1)
        self.w = self.r ** self.I - self.r ** self.J
        self.sink, self.n_out = L, L + 1
        self._build()

    def evaluate(self, flow):
        p = self.A @ flow
        pos = p > 0
        info = -np.sum(p[pos] * np.log(p[pos])) + np.sum(flow * self.w * self.lw)
        cost = np.arange(self.L + 1) @ p + self.L * self.r ** self.L
        return info, cost

    def solve(self, outer=6, x=0.42):
        pi = self.uniform_flow()
        lin0 = self.w * self.lw
        jw = self.A.T @ np.arange(self.L + 1)
        for _ in range(outer):
            pi = self.maximise(lin0 - x * jw, pi)
            info, cost = self.evaluate(pi)
            x = info / cost
        return pi, x


class BoostedProgram(_FlowProgram):
    def __init__(self, q, N):
        self.q, self.r, self.N, self.m = q, 1.0 - q, N, N + 1
        I, J = np.triu_indices(N + 1, k=1)
        It = np.arange(N + 1)
        self.I = np.concatenate([I, It])
        self.J = np.concatenate([J, np.full(N + 1, N + 1)])  # J = N+1 encodes '*'
        self.w = np.concatenate([self.r ** I - self.r ** J, self.r ** It.astype(float)])
        order = np.lexsort((self.J, self.I))
        self.I, self.J, self.w = self.I[order], self.J[order], self.w[order]
        self.sink, self.n_out = N + 1, N + 2
        self._build()

    def parts(self, flow):
        p = self.A @ flow
        pos = p > 0
        IZ = -np.sum(p[pos] * np.log(p[pos])) + np.sum(flow * self.w * self.lw)
        El = np.arange(self.N + 2) @ p
        return IZ, El, p[-1], p

    def solve(self, outer=6, x=0.42):
        pi = self.uniform_flow()
        lin0 = self.w * self.lw
        lw_ = self.A.T @ np.arange(self.N + 2)
        star = self.A.T @ (np.arange(self.N + 2) == self.N + 1).astype(float)
        for _ in range(outer):
            lin = lin0 - x * lw_ - star * math.log(-math.expm1(-x))
            pi = self.maximise(lin, pi)
            IZ, El, s, _ = self.parts(pi)
            beta = math.exp(-x)
            F = IZ - x * El - s * math.log1p(-beta)
            ET = El + s * beta / (1.0 - beta)
            x = x + F / ET  # Newton step on the decreasing function max F(x)
        return pi, x


if __name__ == "__main__":
    import sys
    import warnings

    warnings.filterwarnings("ignore")
    q = float(sys.argv[1]) if len(sys.argv) > 1 else 0.5
    for L in (20, 30):
        _, x = ResetProgram(q, L).solve()
        print(f"reset    L={L}: {x / math.log(2):.13f} bits")
    for N in (19, 29):
        _, x = BoostedProgram(q, N).solve()
        print(f"boosted  N={N}: {x / math.log(2):.13f} bits")
