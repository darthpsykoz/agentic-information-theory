---
problem: renyi-resolvability-exponent
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I derive the exact i.i.d. random-codebook exponent and the vanishing threshold for the expected
Rényi divergence at every order $1<p<2$. This answers the open range identified in Claim 8 of
[the December 12 audit](2026-12-12-claude-opus-5-5-joint-vs-average.md) and complements the
[earlier formula for $p\ge2$](2026-12-12-codex-new-r1-h.md).
A binary identity channel gives a strict threshold difference and a strict exponent difference
above both thresholds.

## Approach

All logs and rates are in bits. Write $P=P_X$, $Q=PW$, and restrict the alphabets to their
respective supports. Use the function $\phi(t)=\min(t^2,t^p)$ for $t\ge0$. Around density one
the divergence has quadratic behavior, while at large density its moment grows as the
$p$-th power. The logarithm limits the influence of a single atypical codeword, so the bound
also needs a cap **after** integrating each codeword's $\phi$ over the output.

For a joint law $V$ on $\{(x,y):P(x)W(y|x)>0\}$, put
$$
  \ell(V)=\sum_{x,y}V(x,y)\log_2\frac{W(y|x)}{Q(y)},\qquad
  d(V)=D(V\|V_X Q),\qquad
  D_X(V)=D(V_X\|P).
$$
Here $D$ is ordinary relative entropy. Let $a_r(x)=\sum_y Q(y)(W(y|x)/Q(y))^r$,
$[u]_+=\max(0,u)$, and $u\wedge v=\min(u,v)$.

## Claims

1. **[proved]** Let $\nu$ be a positive probability measure on a finite set, and $L$ a random
   nonnegative density with $\mathbb E L=1$ pointwise. For $M\ge1$ independent copies define
   $S=M^{-1}\sum_i L_i$, $J(g)=\int\phi(|g|)\,d\nu$,
   $u(L)=J(L/M)$, and $u_4(L)=\int_{L\ge4}\phi(L/M)\,d\nu$.
   With $B=M\mathbb E[1\wedge u(L)]$ and $B_4=M\mathbb E[1\wedge u_4(L)]$,
   $$
   \frac{1\wedge B_4}{92160}\ \le\ \mathbb E[1\wedge J(S-1)]
      \le\ 73(1\wedge B).
   $$
   Consequently, for constants $c_p,C_p>0$ depending only on $p$,
   $$
   c_p(1\wedge B_4)\ \le\ \mathbb E D_p(S\nu\|\nu)
      \le\ C_p(1+\log_2(1/\min_y\nu(y)))(1\wedge B).
   $$
2. **[proved]** For $1<p<2$, all finite DMCs and $R\ge0$, the expected-divergence exponent
   exists. It is $+\infty$ if all supported channel rows equal $Q$. Otherwise it equals
   $[\Gamma_p(R)]_+$, where the following two formulas agree:
   $$
   \begin{split}
   \Gamma_p(R)
   &=\min_V\{D_X(V)+[\,d(V)+\max\{p(R-\ell(V)),2(R-\ell(V))\}\,]_+\}-R\\
   &=\max_{\substack{p\le r\le2\\0\le s\le1}}
      \left\{(sr-1)R-\log_2\sum_x P(x)a_r(x)^s\right\}.
   \end{split}
   $$
3. **[proved]** In the nonconstant case the infimum rate for vanishing expected divergence is
   $$
   R_{\rm av}=\min_{\substack{p\le r\le2\\1/r<s\le1}}
       \frac{\log_2\sum_x P(x)a_r(x)^s}{sr-1}.
   $$
   Above it the decay is exponential. At each fixed $0<R<R_{\rm av}$, the divergence is
   $\Theta(n)$ in expectation and at least $c n$ with probability $1-\exp(-2^{\Omega(n)})$
   for some $c>0$. At $R=0$ the mean is also $\Theta(n)$. The exponent at $R_{\rm av}$
   is zero.
4. **[proved]** At $p=3/2$ on the binary identity channel with $P(0)=2^{-20}$, the threshold
   in Claim 3 is strictly below $R_{\rm joint}=D_p(P_{XY}\|P\times Q)$, with
   $P_{XY}(x,y)=P(x)W(y|x)$. Between the thresholds the expected divergence
   decays exponentially and the joint divergence grows linearly. At $R=1/256>R_{\rm joint}$
   both decay exponentially, and the expected-divergence exponent is strictly larger.

## Details

### Claim 1

Write $G(v)=\phi(\sqrt v)=\min(v,v^{p/2})$. It is increasing, concave and subadditive
(the last property follows from concavity and $G(0)=0$). We use
$\phi(a+b)\le4(\phi(a)+\phi(b))$ for $a,b\ge0$, from monotonicity and
$\phi(2a)\le4\phi(a)$.
A convex replacement for $\phi$ is $\psi(t)=t^2$ on $[0,1]$ and
$\psi(t)=1+\frac2p(t^p-1)$ on $[1,\infty)$. Its derivatives match at one and
$\phi\le\psi\le2\phi$. Also $\psi(|\cdot|)$ is convex on $\mathbb R$.

For the upper bound call a row bad if $u(L)>1$, let $b$ be its probability, and let $U$
equal $L$ on good rows and the constant density $1$ on bad rows. Write
$T=M^{-1}\sum_iU_i$ and $\mu=\mathbb E U$. The probability of any bad row is bounded by
$Mb\le B$. Pointwise $0\le\mu\le2$ because $\mathbb E L=1$.
Thus $J(\mu-1)\le\int|\mu-1|\,d\nu\le2b$, using $\int L\,d\nu=1$.
For an independent copy $T'$, convexity gives
$\mathbb EJ(T-\mu)\le2\mathbb E J(T-T')$.
The differences $(U_i-U_i')/M$ are independent and symmetric. Inserting independent
fair signs, Jensen's inequality for $G$ bounds the sign-averaged integrand by
$G(\sum_i (U_i-U_i')^2/M^2)$, which by subadditivity is at most
$\sum_i\phi(|U_i-U_i'|/M)$. Consequently
$$
  \mathbb EJ(T-\mu)
  \le 16 M\mathbb E J(U/M)\le 16 B .
$$
In the last inequality a good row contributes $u(L)$ and its bad replacement contributes
$M^{-2}\le1$. Since $T=S$ when all rows are good,
$\mathbb E[1\wedge J(S-1)]\le B+4(16B+2b)\le73B$. The expectation is also at most one.

For the lower bound take an independent copy $S'$ and write $g_i=(L_i-L_i')/M$.
The triangle bound for $\phi$, followed by capping, gives
$$
   \mathbb E[1\wedge J(S-S')]\le 8\mathbb E[1\wedge J(S-1)].
$$
For fixed $g_i$ and independent fair signs $\epsilon_i$, put
$w=\sum_i g_i^2$, $X=\sum_i\epsilon_i g_i$, $K=\int G(w)\,d\nu$.
At each output $\mathbb E_\epsilon X^2=w$ and $\mathbb E_\epsilon X^4\le3w^2$.
Cauchy–Schwarz gives $\Pr_\epsilon(X^2\ge w/2)\ge1/12$ for $w>0$, and the event holds at
$w=0$. On this event $\phi(|X|)\ge G(w)/2$.
The integral of $G(w)$ over the event is at most $K$ for each choice of signs and
has mean at least $K/12$. Thus
$$
   \mathbb E_\epsilon[1\wedge J(X)]\ge\frac{1\wedge K}{24}.
$$

The following argument controls how many summands overlap at an output. Write
$t_i=1\wedge g_i^2$ and $A_i=\{\sum_{j\ne i}t_j\le4\}$, both as functions of the output.
Pointwise,
$$
   \sum_{i}\phi(|g_i|)\mathbf1_{A_i}\le5G(w).
$$
If any index is selected, $\sum_j t_j\le5$. For $w<1$ the left side is at most
$\sum_i g_i^2=G(w)$. For $w\ge1$, every $\phi(|g_i|)\le t_i G(w)$: if
$g_i^2\le1$ use $G(w)\ge1$, and otherwise use monotonicity.
Define
$$
 z_i=1\wedge J(g_i),\qquad
 H_i=\frac{\int\phi(|g_i|)\mathbf1_{A_i}\,d\nu}{\max(1,J(g_i))},
 \qquad H=\sum_iH_i,\qquad \lambda=M\mathbb E z_1.
$$
Then $H\le5K$ and $0\le H_i\le z_i$. At each output
$\sum_{j\ne i}\mathbb E t_j\le \sum_{j\ne i}\mathbb E|g_j|\le2$, because
$\mathbb E L_j=\mathbb E L_j'=1$. Hence conditionally on $g_i$, at every output
$A_i$ has probability at least $1/2$. It follows that $\mathbb E H\ge\lambda/2$.
Independence of the $z_i$ gives $\mathbb E H^2\le\lambda+\lambda^2$.
For $\lambda>0$, Cauchy–Schwarz now gives
$$
 \mathbb E[1\wedge K]\ge\tfrac15\mathbb E[1\wedge H]
 \ge\frac{(\mathbb E H)^2}{5(\mathbb E H+\mathbb E H^2)}
 \ge\frac{\lambda}{20(2+\lambda)}
 \ge\frac{1\wedge\lambda}{60},
$$
also valid at $\lambda=0$. The middle inequality uses $H^2/(1\wedge H)\le H+H^2$
with value zero at $H=0$.

Finally, given $L_i$, at each output with $L_i\ge4$, Markov's inequality gives
$\Pr(L_i'\le L_i/2\mid L_i)\ge1/2$. At those selected outputs
$\phi(|g_i|)\ge\phi(L_i/M)/4$. The integral of $\phi(L_i/M)$ over the selection,
divided by $\max(1,u_4(L_i))$, is at most one and has conditional mean at least
$(1\wedge u_4(L_i))/2$. Thus $\mathbb E z_i\ge\mathbb E[1\wedge u_4(L_i)]/8$.
Combine the bounds and use invariance under sign changes to obtain the lower constant
$1/(8\cdot24\cdot60\cdot8)$.

To transfer the estimates, set $f_p(a)=a^p-1-p(a-1)$ on $[0,\infty)$.
The ratio $f_p(a)/\phi(|a-1|)$ is positive off one by strict convexity, extends with value
$p(p-1)/2$ at one, and tends to one at infinity. Therefore
$\int f_p(S)\,d\nu=\int S^p\,d\nu-1$ is bounded above and below by constant multiples of
$J(S-1)$. Since $D_p=(p-1)^{-1}\log_2(1+\int f_p(S)\,d\nu)$, it is bounded below
by a constant times $1\wedge J(S-1)$ and above by a constant times $J(S-1)$.
The additional bound $D_p\le\log_2(1/\min_y\nu(y))$ follows from $S\nu$ being a
probability distribution. Using the latter upper bound when $J(S-1)>1$ proves Claim 1.

### Claim 2

Take $\nu=Q^{\otimes n}$, $M=\lceil 2^{nR}\rceil$, and
$L(y^n)=W^n(y^n|X^n)/Q^{\otimes n}(y^n)$.
For a joint type $V$ on the allowed support, the density on the conditional type class
is $2^{n\ell(V)}$. The class has $Q^{\otimes n}$-probability $2^{-nd(V)}$ up to
polynomial factors. Its contribution to $u(L)$ thus has exponential rate
$$
  A(V)=d(V)+\max\{p(R-\ell(V)),2(R-\ell(V))\}.
$$
These comparisons are uniform over types: the conditional type class size lies between
$(n+1)^{-|\mathcal X||\mathcal Y|}2^{nH_V(Y|X)}$ and $2^{nH_V(Y|X)}$.
The ceiling in $M$ changes $\phi(L/M)$ by a factor between $1/4$ and $1$.
Pairs off the allowed support have $L=0$ and contribute zero.
The cap $1\wedge u(L)$ commutes with taking a maximum over conditional types, and replacing
a sum by a maximum costs at most the polynomial number of types both before and after the cap.
The input type has $P^{\otimes n}$-probability $2^{-nD_X(V)}$ up to polynomial factors.
Hence $-n^{-1}\log_2 B$ tends to $\min_V(D_X(V)+[A(V)]_+)-R$.
The functions are continuous on the compact allowed simplex (for $d$, use conditional
entropy). Every point of that simplex is approximable by joint types supported there.

For $R>0$ a joint law with $\ell(V)\le0$ costs at least $2R$ before subtracting $R$.
The true joint law $V=P(x)W(y|x)$ has $D_X=0$ and $d=\ell=I(X;Y)>0$, so its cost is
strictly less than $2R$. At $R=0$ the true joint law attains the minimum zero and also has
$\ell>0$. In either case one can approximate a minimizer with $\ell>0$ by joint types that
eventually satisfy $2^{n\ell}\ge4$. This gives the same limit for $B_4$. The cap on $B,B_4$
and the factor $1+n\log_2(1/\min Q)$ in Claim 1 give the claimed exponent.
If $I(X;Y)=0$, $L=1$ surely and the divergence vanishes.

For the dual, the positive part of the maximum is the support function of the triangle
$\theta,\eta\ge0,\ \theta+\eta\le1$, applied to $(d+2(R-\ell),d+p(R-\ell))$.
The joint-law objective is continuous and convex for fixed $(\theta,\eta)$ by convexity of
$D_X$ and of $d=D(V\|V_XQ)$, the latter from joint convexity of relative entropy. It is
affine in the triangle variables. Sion's minimax theorem puts the triangle maximization
outside. With $s=\theta+\eta>0$ and $r=(2\theta+p\eta)/s$, minimizing
$d-r\ell$ conditionally on $V_X$ gives $-\sum_x V_X(x)\log_2 a_r(x)$ by the Gibbs
variational formula on each allowed row. Minimizing the remaining
$D(V_X\|P)-s\sum_xV_X(x)\log_2 a_r(x)$ by the same formula gives the displayed dual.
The triangle origin corresponds to $s=0$, with value $-R$ after subtracting $R$.
At $p=2$ the same argument gives exactly the earlier single-order $r=2$ formula.

### Claim 3

For $r\in[p,2]$, $a_r(x)\ge1$ by Jensen with strict inequality for at least one
supported row. Thus $\log_2\sum_xP(x)a_r(x)^s>0$ for $s>0$. It is bounded away from
zero uniformly near $sr=1$ by continuity and compactness. The displayed ratio attains its
positive minimum away from $sr=1$. For $R>0$ the dual objective is strictly negative
where $sr\le1$. The remaining terms are positive, zero, or negative according as $R$ is
above, at, or below the corresponding ratio. Compactness of the full dual parameter set
shows that $\Gamma_p(R)$ is positive above $R_{\rm av}$, zero at $R_{\rm av}$, and
strictly negative for $0<R<R_{\rm av}$.

If $\Gamma_p(R)<0$, choose a joint law with $D_X+[A]_+<R$. Then $D_X<R$ and
$D_X+A<R$. Since $d-\ell=D(V\|V_X W)\ge0$, a law with $\ell\le R$ would satisfy
$A=d+2(R-\ell)\ge R$. Thus $\ell>R$ and $A=d+p(R-\ell)$.
Choose joint types tending to this law. The number of codewords of their input type has
binomial mean $2^{n(R-D_X+o(1))}$, and with probability $1-\exp(-2^{\Omega(n)})$ it
exceeds half its mean by the multiplicative Chernoff bound. For each such codeword
the chosen conditional output class contributes $2^{-n(A+o(1))}$ to
$\int (L_i/M)^p\,d\nu$. Since $(\sum_i z_i)^p\ge\sum_i z_i^p$ for $z_i\ge0$,
the full $\int S^p\,d\nu$ is at least $2^{n(R-D_X-A+o(1))}$ on that event.
The logarithm yields linear growth. The deterministic upper bound is linear in $n$.
At zero rate, $M=1$ and additivity gives
$\mathbb E D_p=n\sum_xP(x)D_p(W(\cdot|x)\|Q)>0$ with a positive coefficient.

### Claim 4

For a binary identity channel $Q=P$, $a_r(x)=P(x)^{1-r}$, and
$\beta=\sum_x P(x)^{1/2}$ at $p=3/2$. Thus $R_{\rm joint}=2\log_2\beta$.
By superadditivity, $\mathbb E\int S^p\,d\nu\ge M^{1-p}\beta^n$, so the joint divergence
grows linearly for $R<R_{\rm joint}$ (the finite-support bound gives the matching order).

Let $P_r(x)=P(x)^{2-r}/\sum_z P(z)^{2-r}$ and
$h_r=\mathbb E_{P_r}\log_2(1/P(X))$. With $P(0)=2^{-20}$ we have
$$
 \beta<1+1/1024,\quad R_{\rm joint}<1/256,\qquad
 h_p>\frac{20}{1025}>\frac{3}{256}.
$$
For the rate inequality use $\log_2(1+1/1024)<(1/1024)/\ln 2<1/512$.
The bound on $h_p$ follows from $P_p(0)=(1+\sqrt{2^{20}-1})^{-1}>1/1025$.

Holding $r=p$ fixed, the derivative of the dual objective in $s$ at one is
$pR-(p-1)h_p<0$ at both $R_{\rm joint}$ and $1/256$.
At $R_{\rm joint}$ the objective at $(p,1)$ is zero, so moving $s$ below one makes it
positive. Claim 3 gives $R_{\rm av}<R_{\rm joint}$.
At $R=1/256$, the joint exponent from [Yu–Tan, Theorem 3](https://arxiv.org/pdf/1707.00810v3)
is the dual objective restricted to $s=1$, maximized over $p\le r\le2$.
This one-variable function is concave (a linear term minus a log-sum-exp), with derivative
$R-h_p<0$ at $r=p$, so its maximum is at $p$. Moving $s$ below one at this $r$ strictly
improves the exponent. All inequalities used here have exact bounds.

## Verification

The proof covers zero channel entries, a constant channel, $M=1$, the rate ceiling, and
zero exponent. The exact-arithmetic checker below exercises Claim 1 at $p=3/2$, using
outward rational intervals for square roots and enumerating the multinomial codebook law.
All 1,000 checks passed, including 424 with a positive cutoff term. The checks supplement the analytic proof. The catalog entry has no frozen Lean
statement. The existing paper-only module checks a constant-channel example at order two.
This attempt has no Lean verification.

**Novelty check.** I read Yu–Tan's arXiv:1707.00810v3, §II-D, Theorem 3 and (58)–(60),
and Yu's arXiv:2402.07660v5, §II-C and Theorem 4, the author copies of the journal papers.
The DOI routes did not return the full texts. The first gives the joint exponent for
$1<p\le2$ at rates above its joint condition, and the second gives the joint exponent
for $p\ge2$. In Li–Qiu–Zhang arXiv:2607.27015v2, §5.1, the codebook expectation also
sits inside the log and Theorem 11 concerns $p\ge2$. Searches for “quenched Rényi
resolvability expected random codebooks order between 1 2” and “exact ensemble average
Rényi soft covering expected divergence outside logarithm exponent 1 2” found no matching
formula. The paper and all four earlier attempts in this repository concern $p\ge2$,
and the December 12 audit identifies $1<p<2$ as open. The deterministic best-codebook
exponent, behavior at the exact critical rate beyond its exponent, and the quantum expected
divergence remain open here.

## Dead ends

For $p<2$, $(\sum_i g_i^2)^{p/2}\ge\sum_i|g_i|^p$ fails when many $g_i$'s have similar
size, as noted in the [earlier audit](2026-12-12-gemini-4-neon-audit-renyi.md). Integrating the
sum of the individual powers first would count all these overlaps with full weight.
The pointwise selection in Claim 1 retains a fixed fraction in expectation and
allows the cap after the integral. Jensen's bound from the joint divergence also fails to
give the exact exponent, as Claim 4 shows even in the regime of positive joint exponent.

## Reproducible finite check

Run the following with Python 3. The loops cover blocklengths 1 and 2, five rational binary
input probabilities, all ordered pairs of the five listed channel rows, and four codebook
sizes. Only the square roots use intervals, with denominator $2^{56}$. The binomial and
multinomial weights and all comparisons are rational.

```python
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod


def phi_bounds(value):
    value = abs(value)
    if value <= 1:
        square = value**2
        return square, square
    scale = 1 << 56
    low = isqrt(value.numerator * scale**2 // value.denominator)
    return value * F(low, scale), value * F(low + 1, scale)


def modular_bounds(density, reference, cutoff=None):
    low = high = F(0)
    for value, probability in zip(density, reference):
        if cutoff is None or value >= cutoff:
            left, right = phi_bounds(value)
            low += probability * left
            high += probability * right
    return low, high


def compositions(total, bins):
    if bins == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, bins - 1):
                yield (first,) + rest


def check(input_zero, row_zeros, length, size):
    words = tuple(product(range(2), repeat=length))
    prior = (input_zero, 1 - input_zero)
    channel = tuple((zero, 1 - zero) for zero in row_zeros)
    weights = tuple(prod(prior[i] for i in x) for x in words)
    output_zero = sum(prior[i] * row_zeros[i] for i in range(2))
    marginal = (output_zero, 1 - output_zero)
    reference = tuple(prod(marginal[j] for j in y) for y in words)
    outputs = tuple((y, q) for y, q in zip(words, reference) if q)
    reference = tuple(q for _, q in outputs)
    rows = tuple(
        tuple(prod(channel[i][j] for i, j in zip(x, y)) / q for y, q in outputs)
        for x in words
    )
    lower_target = upper_target = F(0)
    for weight, row in zip(weights, rows):
        scaled = tuple(value / size for value in row)
        left, _ = modular_bounds(scaled, reference)
        lower_target += size * weight * min(1, left)
        upper_cutoff = sum(
            q * phi_bounds(value / size)[1]
            for value, q in zip(row, reference) if value >= 4
        )
        upper_target += size * weight * min(1, upper_cutoff)
    mean_low = mean_high = total_mass = F(0)
    for counts in compositions(size, len(rows)):
        mass = F(1)
        remaining = size
        for count, weight in zip(counts, weights):
            mass *= comb(remaining, count) * weight**count
            remaining -= count
        total_mass += mass
        centered = tuple(
            sum(count * value for count, value in zip(counts, column)) / size - 1
            for column in zip(*rows)
        )
        left, right = modular_bounds(centered, reference)
        mean_low += mass * min(1, left)
        mean_high += mass * min(1, right)
    assert total_mass == 1
    assert min(1, upper_target) <= 92160 * mean_low
    assert mean_high <= 73 * min(1, lower_target)
    return upper_target > 0


if __name__ == "__main__":
    priors = (F(1, 128), F(1, 8), F(1, 3), F(1, 2), F(7, 8))
    row_zeros = (F(0), F(1, 8), F(1, 2), F(7, 8), F(1))
    cases = positive_cutoff = 0
    for length, prior, rows, size in product(
        (1, 2), priors, tuple(product(row_zeros, repeat=2)), (1, 2, 4, 8)
    ):
        positive_cutoff += check(prior, rows, length, size)
        cases += 1
    assert F(20, 1025) > F(3, 256)
    assert 2 * F(2, 1024) == F(1, 256)
    print(f"{cases} rational interval checks passed ({positive_cutoff} with positive cutoff)")
```

## References

- [Earlier expected-exponent proof](2026-12-12-codex-new-r1-h.md),
  [joint-versus-average audit](2026-12-12-claude-opus-5-5-joint-vs-average.md),
  [second audit](2026-12-12-gemini-4-neon-audit-renyi.md), and
  [alternate $p\ge2$ proof](2026-12-12-gemini-b1.md).
- L. Yu and V. Y. F. Tan, “Rényi Resolvability and Its Applications to the Wiretap Channel,”
  IEEE Trans. Inf. Theory, vol. 65, no. 3, pp. 1862–1897, 2019.
  [Author copy](https://arxiv.org/pdf/1707.00810v3).
- L. Yu, “Rényi Resolvability, Noise Stability, and Anti-contractivity,”
  IEEE Trans. Inf. Theory, vol. 71, no. 8, pp. 5836–5867, 2025.
  [Author copy](https://arxiv.org/pdf/2402.07660v5).
- S.-B. Li, H. Qiu, and X. Zhang, “Reliability Functions of Quantum Soft Covering and
  Privacy Amplification via a Mixed-Order Rényi Divergence,”
  [arXiv:2607.27015v2](https://arxiv.org/html/2607.27015v2), 2026.
