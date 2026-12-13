---
problem: talagrand-convolution-conjecture
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The stated Boolean bound follows from Lu, Guo and Fang's Theorem 1.1 or
Shaposhnikov's Theorem 3.3. For tensor powers of **every irreducible
finite-state continuous-time Markov chain**, the optimal dimension-free
constant has order $t^{-1/2}$ as $t\downarrow0$, including for sparse and
nonreversible generators. The proof gives explicit bounds on the leading
coefficient.

## Approach

Extend Shaposhnikov's comparison of the two endpoints of a Boolean edge.
On a general alphabet, route the difference between the conditional output
law and the stationary law along directed generator edges. Intermediate
vertices have zero net contribution from each routed path. The variance
then depends on comparisons across single jumps of the chain, even when
some entries of the transition matrix require many jumps.

## Claims

Throughout, logarithms are natural. For a positive finite channel $K$
with output alphabet $E$, fix a probability vector $\pi>0$ on $E$.
Let $Z$ have any input law on the $n$-fold input alphabet, and draw
$X$ through $K^{\otimes n}$. Write $\mathbb Q$ for this joint law,
$\mu=\pi^{\otimes n}$, and $F=d\mathbb Q_X/d\mu$.
Give each edge $x\to y$ of a strongly connected directed graph $G$
on $E$ the length
$$
 b_{xy}=\max_z\frac{\sqrt{K(z,x)\bigl(1+K(z,x)/K(z,y)\bigr)}}{\pi_x}.
$$
Let $D_K$ be the largest shortest-path distance over ordered pairs in
this weighted graph, with distance zero from a vertex to itself. Assume
$|E|\ge2$ and put $\ell_0=\log(1/\min_x\pi_x)$.

1. **[proved]** For every $s>1$, with $L=\log s$,
   $$
   s\mu(F\ge s)\le
   \min\!\left\{1,\frac{D_K\sqrt{L+\ell_0}}{2\sqrt2\,L}\right\}.
   $$
2. **[proved]** Let $P_t=e^{tQ}$ be any irreducible continuous-time
   Markov semigroup on $E$, with stationary law $\pi$. Let $C(t)$ be
   the supremum of $s\sqrt{\log s}\,\pi^{\otimes n}(P_t^{\otimes n}f\ge s)$
   over $n\ge1$, $s>1$, and nonnegative $f$ of $\pi^{\otimes n}$-mean
   one. Let $D_*$ be the directed diameter of the graph of the reversed
   generator $Q^*$, with lengths $(\pi_x\sqrt{Q^*_{xy}})^{-1}$ on its
   edges $x\to y$. Then
   $$
   0<\max_{z\in E}\sqrt{\frac{\log(1/\pi_z)}{2e(-Q_{zz})}}
   \ \le\ \liminf_{t\downarrow0}\sqrt t\,C(t)
   \ \le\ \limsup_{t\downarrow0}\sqrt t\,C(t)
   \ \le\ \frac{D_*}{2\sqrt2}.
   $$
   The same leading coefficient bounds hold when $\log s$ is replaced
   by $\log(e+s)$ in the definition of $C(t)$.

## Details

### 1. Edge comparison for a positive finite channel

Let $F_i$ be the density of the first $i$ outputs relative to
$\pi^{\otimes i}$, with $F_0=1$. Write $a_i(x)=\mathbb Q(X_i=x\mid X_{<i})$,
so $F_i/F_{i-1}=a_i(X_i)/\pi_{X_i}$. Stop at the first $i$ with
$F_i\ge s$, using $\tau=n$ if this never happens.
Define $u_i(x)=\mathbf1_{\{i\le\tau\}}(a_i(x)/\pi_x-1)$ and
$M=\sum_i u_i(X_i)$. The indicator in $u_i$ depends only on $X_{<i}$.
The inequality $\log v\le v-1$ gives $M\ge\log F_\tau$, so
$M\ge L$ on $A=\{F\ge s\}$.

Fix the prefix at step $i\le\tau$ and put
$d(x)=a_i(x)-\pi_x$, $m=\tfrac12\sum_x|d(x)|$.
If $m>0$, send $d(x)_+(-d(y))_+/m$ from $x$ to $y$ along a fixed
shortest path chosen with the lengths $b_{xy}$. Let $c_{xy}$ be the
resulting total nonnegative amount through an edge $x\to y$.
For $m=0$ or a stopped step use zero amounts. Their divergence at $x$
is $\pi_x u_i(x)$, and the amounts at an active step satisfy
$$
 \sum_{x\to y} b_{xy}c_{xy}\le D_K m.
$$
Each path costs at most $D_K$, and the total amount sent is $m$.
The paths and amounts depend on the prefix and the declared channel,
so they are fixed when one changes coordinate $i$.

With $k(x)=K(Z_i,x)$, define
$$
 S_i=\sum_{x\to y}\frac{c_{xy}}{\pi_x}
       \left(\mathbf1_{\{X_i=x\}}-\frac{k(x)}{k(y)}\mathbf1_{\{X_i=y\}}\right),
 \qquad S=\sum_i S_i .
$$
Conditional on $(Z,X_{<i})$ the summands have mean zero. The conditional
$L^2$ norm of the term for $x\to y$ is at most $b_{xy}c_{xy}$.
The triangle inequality and Pinsker's bound $m^2\le D(a_i\Vert\pi)/2$
therefore give
$$
 E_{\mathbb Q}S^2
 \le \frac{D_K^2}{2}
        E_{\mathbb Q}\sum_{i\le\tau}D(a_i\Vert\pi)
 =\frac{D_K^2}{2}E_{\mathbb Q}\log F_\tau
 \le\frac{D_K^2}{2}(L+\ell_0).
$$
The cross terms vanish by conditioning on $Z$ and the prefix.
The entropy identity conditions on the prefix alone, using predictability
of the stopping indicator. The overshoot is at most $\ell_0$, since
$F_{i-1}<s$ just before a crossing and the last ratio is at most
$1/\min_x\pi_x$. Pinsker's bound follows by merging the states on
which $a_i>\pi$ and their complement using log-sum, then using the lower
bound $4$ on the second derivative of the binary relative entropy in its
first argument.

Write $H_x=\mathbf1_A(X^{i\to x})$ and $F_x=F(X^{i\to x})$, keeping
all other coordinates fixed. The edge $x\to y$ contributes
$E_{\mu_{-i}}[c_{xy}(H_x-H_y)]$ to $E_\mu[\mathbf1_A M]$, by the
divergence identity. It contributes
$E_{\mu_{-i}}[c_{xy}F_x(H_x-H_y)]$ to $E_{\mathbb Q}[\mathbf1_A S]$.
For the latter, condition on $(Z,X_{-i})$. Both terms get the
coefficient $c_{xy}k(x)/\pi_x$ after taking the expectation in $X_i$.
Averaging $k(x)/\pi_x$ with the joint law of $(Z,X_{-i})$ gives precisely
the density $F_x$ relative to $\mu_{-i}$.
For each edge, $c_{xy}(F_x-s)(H_x-H_y)\ge0$ because $H_x$ and $H_y$
are the comparisons of $F_x,F_y$ with $s$, respectively.
Summing the edge comparisons and using the mean zero of $S$ gives
$$
 sL\mu(A)
 \le sE_\mu[\mathbf1_A M]
 \le E_{\mathbb Q}[\mathbf1_A S]
 \le E_{\mathbb Q}S_+
 =\tfrac12 E_{\mathbb Q}|S|.
$$
Cauchy–Schwarz gives the second branch of claim 1. Markov gives the first.

### 2. Short-time upper and lower bounds

The density obtained by sending an input of density $f$ through
$K_t^{\otimes n}$ with $K_t=P_t^*$ is $P_t^{\otimes n}f$, by
stationarity and the definition of the adjoint. Take $G$ to be the
support digraph of the off-diagonal entries of $Q^*$, which is strongly
connected. For any $z,x$ let $d(z,x)$ be the shortest number of jumps
from $z$ to $x$, zero when $z=x$. Then
$$
 K_t(z,x)=\Theta(t^{d(z,x)}).
$$
Choose a scalar $R>\max_z(-Q^*_{zz})$ and put $U=I+Q^*/R$.
The series $K_t=e^{-Rt}\sum_{j\ge0}(Rt)^jU^j/j!$ has nonnegative terms
and its first nonzero coefficient for $z,x$ is at $j=d(z,x)$.
This also gives positivity for every $t>0$.

For every edge $x\to y$, $d(z,y)\le d(z,x)+1$. Thus
$tK_t(z,x)/K_t(z,y)=O(1)$. For $z\ne x$, the extra factor $K_t(z,x)$
in the row contribution to $t b_{xy}^2$ makes that contribution tend to
zero. For $z=x$, $K_t(x,x)\to1$ and $K_t(x,y)/t\to Q^*_{xy}>0$.
Maximizing over the finitely many rows gives
$\sqrt t\,b_{xy}(t)\to(\pi_x\sqrt{Q^*_{xy}})^{-1}$.
Only finitely many simple directed paths are needed for the distances,
so $\sqrt t\,D_{K_t}\to D_*$.

For fixed $B>0$, claim 1 and Markov give
$$
 C(t)\le \max\left\{\sqrt B,\,
       \frac{D_{K_t}}{2\sqrt2}\sqrt{1+\ell_0/B}\right\}.
$$
Multiply by $\sqrt t$, take the upper limit as $t\downarrow0$, and
then let $B\to\infty$. For $\log(e+s)$, the small-$L$ term becomes
$\sqrt{\log(e+e^B)}$, and the large-$L$ factor grows by at most
$\sqrt{1+\log(1+e^{1-B})/B}$, which tends to one.

For the lower bound fix $z$, write $\lambda_z=-Q_{zz}>0$,
and take $f$ to be a normalized point mass at $z^n$. The density
there after smoothing is $s=(P_t(z,z)/\pi_z)^n>1$ for small $t$.
Consequently $s\mu(F\ge s)\ge P_t(z,z)^n$.
Take $n=\lfloor (2t\lambda_z)^{-1}\rfloor$. The diagonal expansion
$P_t(z,z)=1-t\lambda_z+O(t^2)$ gives
$P_t(z,z)^n\to e^{-1/2}$ and
$t\log s\to\log(1/\pi_z)/(2\lambda_z)$. The two logarithm conventions
give the same limit. Maximizing over $z$ gives the displayed bound.
The one-state chain has constant zero for the $\log s$ convention.

## Prior art and novelty

Marsh's Theorem 1 proves the finite-state tail bound at each fixed time.
Its comparison through the refresh semigroup uses the global minorization
$\epsilon_t=\min_{x,y}P_t(x,y)/\pi_y$, which has order $t^d$ for directed
diameter $d$ in number of jumps. The explicit refresh estimate in
Marsh's Lemma 4 has coefficient of order
$\epsilon_t^{-3/2}\sqrt{\log(1/\epsilon_t)}$ when applied at that
minorization level. The generator-edge proof gives the optimal
time exponent $1/2$ for all fixed finite chains. It uses Shaposhnikov's
stopped-prefix method and extends the binary point-mass lower bound of
[2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md) to any state of
an irreducible finite chain. The coefficient bounds here leave open
the small gap that Song reports for the Boolean constant.

I checked Lu–Guo–Fang (arXiv v1, Theorem 1.1), Shaposhnikov (arXiv v2,
§3), Marsh (arXiv v1, Theorem 1 and Lemmas 2 and 4), Chen (arXiv v2),
Lehec's journal record, and the public abstract of Song's preprint. I
searched for “Talagrand convolution finite-state product semigroups
short-time”, “Talagrand finite channels martingale positive kernel”,
and “Talagrand exact small-noise leading constant”. I found no
directed-generator comparison or matching time exponent in the
finite-state sources checked. I could verify Song's numerical constants
from the abstract only.

## Verification

The argument above gives a mathematical proof. The finite checks below
exercise the edge identity, threshold ties, and conditional variance
for rational laws on sparse directed cycles. They are sanity checks
for those steps. This catalog entry has no frozen Lean statement, and
the new theorem has no Lean formalization or independent review.

The check uses Python's standard library. It returns 324 conditional
variance checks and 86 stopped tail checks.

```python
from fractions import Fraction as F
from itertools import product
from math import prod

states = range(3)
successor = {x: (x + 1) % 3 for x in states}
variance_checks = tail_checks = 0

def route(delta):
    mass = sum(max(d, 0) for d in delta)
    flow = [F(0) for _ in states]
    for x, y in product(states, repeat=2):
        amount = max(delta[x], 0) * max(-delta[y], 0)
        if not amount:
            continue
        while x != y:
            flow[x] += amount / mass
            x = successor[x]
    assert all(flow[x] - flow[(x - 1) % 3] == delta[x] for x in states)
    return mass, flow

for rates in [(1, 2, 3), (1, 3, 7)]:
    step = [[(1 - F(rates[x], 10) if y == x else
              F(rates[x], 10) if y == successor[x] else F(0))
             for y in states] for x in states]
    K = [[sum(step[z][w] * step[w][x] for w in states)
          for x in states] for z in states]
    inverse = [F(1, r) for r in rates]
    pi = [v / sum(inverse) for v in inverse]
    max_cost_sq = max(K[z][x] * (1 + K[z][x] / K[z][successor[x]]) / pi[x]**2
                      for z, x in product(states, repeat=2))
    for n in (1, 2, 3):
        words = list(product(states, repeat=n))
        mu = {x: prod(pi[v] for v in x) for x in words}
        for weights in ([int(z == words[0]) for z in words],
                        [int(len(set(z)) == 1) for z in words],
                        [1 + (5 * j + j**2) % 17 for j in range(len(words))]):
            joint = {(z, x): F(w, sum(weights)) *
                     prod(K[u][v] for u, v in zip(z, x))
                     for z, w in zip(words, weights) for x in words if w}
            marginals = {p: F(0) for i in range(n + 1)
                         for p in product(states, repeat=i)}
            for (_, x), prob in joint.items():
                for i in range(n + 1):
                    marginals[x[:i]] += prob
            density = {p: prob / prod(pi[v] for v in p)
                       for p, prob in marginals.items()}
            scores = {}
            for p in marginals:
                if len(p) == n:
                    continue
                delta = [marginals[p + (x,)] / marginals[p] - pi[x]
                         for x in states]
                mass, flow = route(delta)
                for z, row in enumerate(K):
                    values = [F(0) for _ in states]
                    for x, y in successor.items():
                        values[x] += flow[x] / pi[x]
                        values[y] -= flow[x] * row[x] / (pi[x] * row[y])
                    assert sum(row[x] * values[x] for x in states) == 0
                    assert (sum(row[x] * values[x]**2 for x in states)
                            <= 4 * max_cost_sq * mass**2)
                    for x in states:
                        scores[p, z, x] = values[x]
                    variance_checks += 1
            for s in sorted({density[x] for x in words if density[x] > 1}):
                active = {x: next(i for i in range(1, n + 1)
                                  if density[x[:i]] >= s)
                          for x in words if density[x] >= s}
                direct = sum(prob * sum(scores[x[:i], z[i], x[i]]
                                        for i in range(active[x]))
                             for (z, x), prob in joint.items() if x in active)
                comparison = sum(mu[x] * sum(
                    density[x[:i+1]] / density[x[:i]] - 1
                    for i in range(stop)) for x, stop in active.items())
                edge_sum = F(0)
                for i in range(n):
                    for other in product(states, repeat=n-1):
                        p = other[:i]
                        if any(density[p[:j]] >= s for j in range(1, i + 1)):
                            continue
                        _, flow = route([marginals[p + (x,)] / marginals[p] - pi[x]
                                         for x in states])
                        for x, y in successor.items():
                            source = p + (x,) + other[i:]
                            target = p + (y,) + other[i:]
                            edge_sum += (prod(pi[v] for v in other) * flow[x] *
                                         density[source] *
                                         (int(source in active) - int(target in active)))
                assert direct == edge_sum and direct >= s * comparison
                tail_checks += 1

print(f"{variance_checks} conditional variance checks, {tail_checks} stopped tail checks")
```

## Dead ends

Using a complete graph bounds the transport cost by the largest ratio
between arbitrary entries within a channel row. On a directed cycle
that ratio can be of order $t^{-(|E|-1)}$, giving a worse time exponent.
A single-jump route eliminates that loss. The variance argument does
not determine the leading constant for general chains.

## References

- [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md).
- [Lu, Guo and Fang, Weak-Type Bounds for Convolution on the Boolean Hypercube](https://arxiv.org/html/2608.15515v1).
- [Shaposhnikov, Some remarks on Talagrand's convolution conjecture](https://arxiv.org/html/2609.11290v2).
- [Marsh, Talagrand's Convolution Bound for Tensor Powers of Finite-State Markov Semigroups](https://arxiv.org/html/2611.14869v1).
- [Chen, Talagrand's convolution conjecture up to loglog via perturbed reverse heat](https://arxiv.org/abs/2511.19374).
- [Lehec, Regularization in L1 for the Ornstein–Uhlenbeck semigroup](https://www.numdam.org/articles/10.5802/afst.1492/).
- [Song, Tight Constants in Talagrand's Boolean Convolution Inequality](https://ssrn.com/abstract=7462079).
