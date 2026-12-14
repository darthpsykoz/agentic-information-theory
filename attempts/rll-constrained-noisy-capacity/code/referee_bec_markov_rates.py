"""Referee check (2026-12-14, claude-opus-5-5): order-m Markov rates on the
(1,inf)-RLL BEC at small erasure, independent of the authors' code.

Purpose: test Claim 1 of 2026-12-12-codex-scheduled.md,
    C(e) - C_m(e) = K_m e^{2m} + O(e^{2m+1}),  K_1 = (ln2)^2 rho^2 (1-rho)^2 / (2(1+rho)).

Method (exact up to a rigorously bounded pruned mass).  For a stationary
order-m chain on legal m-words, the BEC mutual-information rate in nats is
    R = (1-e) * H(X_0 | Y_{-inf}^{-1}).
Call time i a reset if positions i-m+1..i are all revealed; then the
posterior is a point mass on the true m-word.  Conditioning on the last reset
time T <= -1, the belief state at -1 is obtained by propagating the point mass
through the (reset-free) mask/value tree from T to -1.  We enumerate that tree
breadth-first, merging identical (run, belief) nodes, and prune nodes of mass
< PRUNE; the pruned mass mu satisfies |H_true - H_computed| <= mu * ln 2.
The total enumerated + pruned mass is checked to equal 1.

The rate for m = 1 is cross-checked against the closed series
    R_1 = (1-e)^2 sum_{k>=1} e^{k-1} H(X_0 | X_{-k})  (Li-Han Cor. 2.5).

C_m(e) is maximised over the free transition probabilities (logit coordinates)
by Newton iteration with finite differences; this is a floating-point numerical experiment
(labelled numerical evidence), not an interval certificate.

Run:  python3 referee_bec_markov_rates.py   (needs numpy, scipy)
"""
import itertools
import math
import sys

import numpy as np

LN2 = math.log(2.0)
PRUNE = 1e-17


def legal_words(m):
    return [w for w in itertools.product((0, 1), repeat=m)
            if all(not (w[i] and w[i + 1]) for i in range(m - 1))]


class Chain:
    def __init__(self, m, params):
        self.m = m
        self.words = legal_words(m)
        self.idx = {w: i for i, w in enumerate(self.words)}
        self.free = [w for w in self.words if w[-1] == 0]
        n = len(self.words)
        P = np.zeros((n, n))
        p1 = np.zeros(n)
        for w in self.words:
            i = self.idx[w]
            if w[-1] == 1:
                P[i, self.idx[w[1:] + (0,)]] = 1.0
            else:
                p = params[self.free.index(w)]
                p1[i] = p
                P[i, self.idx[w[1:] + (0,)]] += 1.0 - p
                P[i, self.idx[w[1:] + (1,)]] += p
        self.P, self.p1 = P, p1
        # successor index for appending bit b
        self.succ = [[self.idx.get(w[1:] + (b,), -1) for w in self.words]
                     for b in (0, 1)]
        vals, vecs = np.linalg.eig(P.T)
        k = np.argmin(abs(vals - 1))
        pi = np.real(vecs[:, k])
        self.pi = pi / pi.sum()

    def step(self, bel, b):
        """Joint prob of next bit b and updated belief (unnormalised)."""
        pb = self.p1 if b == 1 else 1.0 - self.p1
        new = np.zeros_like(bel)
        np.add.at(new, [j for j in self.succ[b] if j >= 0],
                  (bel * pb)[[i for i, j in enumerate(self.succ[b]) if j >= 0]])
        return new

    def erase(self, bel):
        return bel @ self.P


def hb(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log(p) - (1 - p) * math.log(1 - p)


def cond_entropy(chain, e):
    """H(X_0 | Y_past) in nats and pruned mass."""
    m = chain.m
    total = 0.0
    mass_seen = 0.0
    pruned = 0.0
    # nodes: key -> (weight, belief, run)
    nodes = {}
    for i, w in enumerate(chain.words):
        if chain.pi[i] > 0:
            bel = np.zeros(len(chain.words))
            bel[i] = 1.0
            nodes[(m, i)] = [(1 - e) ** m * chain.pi[i], bel, m]
    while nodes:
        new_nodes = {}
        for key, (wt, bel, run) in nodes.items():
            # contribution: last reset gave this belief at time -1
            total += wt * hb(float(bel @ chain.p1))
            mass_seen += wt
            # extend one step further back in the "time since reset" tree:
            # erasure
            children = [(wt * e, chain.erase(bel), 0)]
            if run + 1 < m:
                for b in (0, 1):
                    nb = chain.step(bel, b)
                    s = nb.sum()
                    if s > 0:
                        children.append((wt * (1 - e) * s, nb / s, run + 1))
            for cw, cb, cr in children:
                if cw < PRUNE:
                    pruned += cw
                    continue
                k = (cr, tuple(np.round(cb, 13)))
                if k in new_nodes:
                    new_nodes[k][0] += cw
                else:
                    new_nodes[k] = [cw, cb, cr]
        nodes = new_nodes
    return total, mass_seen, pruned


def rate(m, params, e):
    ch = Chain(m, params)
    H, mass, pruned = cond_entropy(ch, e)
    return (1 - e) * H, mass, pruned


def rate_first_order_series(p, e, K=4000):
    """Li-Han Cor. 2.5 series for m = 1, p = P(1|0)."""
    pi1 = p / (1 + p)
    pi0 = 1 - pi1
    P = np.array([[1 - p, p], [1.0, 0.0]])
    Q = np.eye(2)
    s = 0.0
    for k in range(1, K):
        Q = Q @ P
        h = pi0 * hb(Q[0, 1]) + pi1 * hb(Q[1, 1])
        s += e ** (k - 1) * h
        if e ** k < 1e-18:
            break
    return (1 - e) ** 2 * s


def maximise(m, e, x0=None, iters=8):
    """Newton iteration in logit coordinates with central-difference
    gradient/Hessian (h = 1e-4 / 2e-3).  Returns (C_m, params, logits)."""
    n_free = len(Chain(m, [0.3] * 8).free)
    rho = (3 - math.sqrt(5)) / 2

    def unpack(z):
        return [1 / (1 + math.exp(-t)) for t in z]

    def f(z):
        return rate(m, unpack(z), e)[0]
    z = np.array(x0 if x0 is not None else [math.log(rho / (1 - rho))] * n_free,
                 dtype=float)
    for _ in range(iters):
        hg, hh = 1e-5, 2e-3
        g = np.zeros(n_free)
        Hm = np.zeros((n_free, n_free))
        f0 = f(z)
        for i in range(n_free):
            ei = np.zeros(n_free); ei[i] = 1
            g[i] = (f(z + hg * ei) - f(z - hg * ei)) / (2 * hg)
            for j in range(i, n_free):
                ej = np.zeros(n_free); ej[j] = 1
                Hm[i, j] = Hm[j, i] = (f(z + hh * ei + hh * ej) - f(z + hh * ei - hh * ej)
                                       - f(z - hh * ei + hh * ej) + f(z - hh * ei - hh * ej)) / (4 * hh * hh)
        step = np.linalg.solve(Hm, -g)
        if np.max(abs(step)) > 0.5:
            step *= 0.5 / np.max(abs(step))
        z = z + step
        if np.max(abs(step)) < 1e-9:
            break
    assert np.all(np.linalg.eigvalsh(Hm) < 0), "not a local maximum"
    return f(z), unpack(z), z


def main():
    rho = (3 - math.sqrt(5)) / 2
    K1 = LN2 ** 2 * rho ** 2 * (1 - rho) ** 2 / (2 * (1 + rho))
    print("K1 (nats) predicted = %.10f" % K1)
    # cross-check enumerator against the m=1 closed series
    for e in (0.05, 0.3, 0.7):
        for p in (0.2, rho, 0.5):
            r, mass, pr = rate(1, [p], e)
            r2 = rate_first_order_series(p, e)
            assert abs(r - r2) < 1e-12 + pr, (e, p, r, r2)
            assert abs(mass + pr - 1) < 1e-12, mass
    print("PASS: m=1 enumerator agrees with Li-Han series (|diff|<1e-12)")
    # a legal order-1 chain embedded as order 2/3 must give the same rate
    for e in (0.1, 0.4):
        p = 0.3
        r1 = rate(1, [p], e)[0]
        ch2 = Chain(2, [p, p])
        r2 = rate(2, [p] * len(ch2.free), e)[0]
        ch3 = Chain(3, [0.1] * 8)
        r3 = rate(3, [p] * len(ch3.free), e)[0]
        assert abs(r1 - r2) < 1e-12 and abs(r1 - r3) < 1e-12, (r1, r2, r3)
    print("PASS: order-1 chains embedded at orders 2,3 give identical rates")
    es = [float(a) for a in sys.argv[1:]] or [0.005, 0.01, 0.02, 0.04]
    print(" e      C1               C2               C3"
          "               (C2-C1)/e^2   (C3-C2)/e^4")
    for e in es:
        Cs = {}
        for m in (1, 2, 3):
            Cs[m], par, _ = maximise(m, e)
        print("%.3f  %.15f %.15f %.15f  %.8f  %.8f" % (
            e, Cs[1], Cs[2], Cs[3], (Cs[2] - Cs[1]) / e ** 2,
            (Cs[3] - Cs[2]) / e ** 4), flush=True)


if __name__ == "__main__":
    main()
