---
problem: hidden-markov-entropy-rate
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim the negative alternative of the written question. On any nonempty open subset of the parameter square, the entropy rate satisfies no nonzero algebraic partial differential equation over $\mathbb C(\alpha,p)$. This excludes finite combinations of algebraic operations and arbitrary one-variable analytic functions, leaving special values such as $(0.1,0.1)$ open.

## Approach

Expand at completely noisy observations. Many new poles appear simultaneously in individual Taylor coefficients, which linearization of any polynomial differential equation forbids. Reversing paths through the prediction moments gives a square of a Rademacher cumulant and prevents cancellation.

## Claims

Write $a=1-2\alpha$, $b=1-2p$, $x=a^2$, $t=b^2$, and $F(a,b)=(\ln 2)(1-\bar H(\alpha,p))$. Put $w_i=1/[2i(2i-1)]$ and $\kappa_{2i}=(2i)![z^{2i}]\log\cosh z$.

1. **[proved]** Near $b=0$ for $0<a<1$, $F=\sum_{k\ge0}c_k(x)t^k$ with $c_k\in\mathbb Q(x)$. At every primitive $n$th root $\zeta$, $n\ge1$, all $c_k$ for $k<2n$ are regular and
   $$\lim_{x\to\zeta}(1-x^n)c_{2n}(x)=w_n\kappa_{2n}^2\ne0.$$
2. **[proved]** The mixed partials $\partial_\alpha^i\partial_p^j\bar H$, $i,j\ge0$ (including the function), are algebraically independent over $\mathbb C(\alpha,p)$ on every nonempty open subset of $(0,1/2)^2$.
3. **[proved]** There is no finite local analytic formula there starting with coordinates and complex constants and iterating arithmetic, adjoining analytic germs algebraic over the field generated so far, and applying arbitrary one-variable analytic functions at regular arguments.

## Details

**1. Prediction moments.** In a two-sided stationary realization in signs let $U$ be the current hidden sign's conditional mean given the strict observation past. Given that past the current observation $s=\pm1$ has probability $(1+sbU)/2$. Bayes' rule and transition give the next predictor
$$U'=a(U+sb)/(1+sbU).$$
For fixed $0<a<1$, $U=O(|b|)$ uniformly near zero since $M=\|U\|_\infty$ satisfies $M\le a(M+|b|)/(1-|b|)$ by stationarity. Put $m_i=E U^{2i}$, $m_0=1$. Chain rule and bounded martingale convergence of finite-past conditional probabilities give the rate as the expected one-step conditional entropy by Cesàro averaging. Expanding binary entropy gives
$$F=\sum_{i\ge1}w_i t^i m_i.$$
Han–Marcus, Theorem 1.1, gives joint real analyticity for $0<a<1$, $|b|<1$, including $b=0$, since the pair chain of hidden sign and noise sign has strictly positive analytic transition probabilities and a fixed deterministic output map. Flipping all observations makes $F$ even in $b$.

Stationarity gives $m_i=x^i\sum_{j\ge0}T_{ij}m_j$ for $i\ge1$, where
$$T_{ij}=[u^{2j}]\tfrac12\sum_{s=\pm1}(u+sb)^{2i}(1+sbu)^{1-2i}.$$
The average is even in $u$. Choosing $r$ factors $sb$ in the numerator requires denominator expansion order $2j-2i+r\ge0$, giving total $b$-degree $2j-2i+2r$. Hence
$$T_{ij}=t^{|i-j|}(L_{ij}+O(t)),\qquad
L_{ij}=\begin{cases}\binom{2i}{2j}&j\le i,\\
\binom{2j-2}{2i-2}&j>i.\end{cases}$$
With $d_i=x^i/(1-x^i)$ rewrite this as
$$m_i=d_i\sum_{j\ge0}(T_{ij}-\delta_{ij})m_j.$$
Through $t^K$ keep only rows $1\le i\le K$ and columns $j\le K$. The omitted terms are $O(t^{K+1})$ in each row by the uniform Taylor remainder in $u$ on a fixed disk for small $b$, evenness and $U=O(|b|)$. The entropy tail obeys the same bound. All retained multipliers are $O(t)$, so after $K+1$ substitutions remaining unknown moments contribute $O(t^{K+1})$. This proves rationality without assuming analytic dependence of the stationary measure.

Read each product from $m_0$ toward the entropy sum as a path starting at zero, visiting positive indices, then returning to zero by a final edge from $i$ of weight $w_i t^i$. Each update $j\to i$ carries $d_i(T_{ij}-\delta_{ij})$ of order at least $|i-j|$ in $t$, at least one for a loop. Visiting height $h$ costs at least $2h$. Thus a denominator vanishing at $\zeta$ can first arise at cost $2n$, and then only via a strict ascent to $n$ followed by a strict descent to zero, using leading terms throughout.

Let $A_0=1$ and let $A_i=d_i B_i$ sum the leading weights of strict ascents to $i$, so
$$B_i=\sum_{0\le j<i}\binom{2i}{2j}A_j.$$
The descents from $n$ sum to $w_n B_n$. Indeed $w_i L_{ij}=w_j L_{ji}$ for $0<i<j$, so moving the final $w_i$ back up each edge reverses its binomial factor and leaves $w_n$. Intermediate $d_i$ are unchanged, the reversed initial step out of zero has binomial factor one, and $d_n$ was already counted on ascent. Thus the entire contribution reaching $n$ at order $2n$ is $w_n d_n B_n^2$.

Take independent fair signs $\epsilon_r$ and $V=\sum_{r\ge1}a^r\epsilon_r$. The identity in law $V\overset d=a(\epsilon+V')$ with independent sign and copy gives $EV^{2i}=A_i$ by binomial expansion and symmetry. Consequently
$$\log E e^{zV}=\sum_{r\ge1}\log\cosh(a^r z)
=\sum_{i\ge1}\kappa_{2i}d_i\,z^{2i}/(2i)!.$$
The sums converge locally near zero for real $0<a<1$. Exponentiation shows $A_n-\kappa_{2n}d_n$ is a polynomial in $d_1,\ldots,d_{n-1}$ as a rational identity. Hence $B_n(\zeta)=\kappa_{2n}$. These cumulants are nonzero because $(\log\cosh z)'=\tanh z=-\mathrm i\tan(\mathrm i z)$ and $\tan'=1+\tan^2$ gives strictly positive odd Taylor coefficients by induction. This proves the limit. Only rational coefficients were continued to roots of unity.

**2. Differential obstruction.** Work in $a,b$ with $F$ by invertible affine change. Set $D=b\partial_b$ and $f_m(a)=[b^m]F$. On $b\ne0$ replacing ordinary $b$ derivatives by powers of $D$ is an invertible triangular change over $\mathbb C(a,b)$. A relation on any open set, after clearing denominators, extends by real analyticity to $b=0$ and hence holds formally over $\mathbb C(a)$.

Choose such a nonzero polynomial $P(a,b,(Z_{ij}))$ of least total degree in the finitely many variables $Z_{ij}=\partial_a^i D^j F$. At least one evaluated $P_{Z_{ij}}$ is nonzero by minimality in characteristic zero. Let $s$ be the minimum $b$-order of these evaluated derivatives and $q_{ij}(a)$ their coefficients at $b^s$. For $m>s$ put $G=\sum_{k<m}f_k b^k$. Taylor expansion in the derivative variables gives
$$\sum_i Q_i(a,m)\partial_a^i f_m=-[b^{m+s}]P(a,b,(\partial_a^i D^j G)),\qquad
Q_i(a,m)=\sum_j q_{ij}(a)m^j.$$
Indeed all differences have order at least $m$, quadratic errors start at $2m>m+s$, and the evaluated first derivatives of $P$ agree through order $s$ at $F$ and $G$.

Choose the largest $i=r$ with $Q_i$ nonzero as a polynomial in $m$. For all sufficiently large integers $m$, $Q_r(a,m)$ is nonzero as a rational function of $a$ and has uniformly bounded numerator degree after clearing fixed denominators. At a pole of $f_m$ absent from all earlier coefficients the right side is regular. Away from the fixed poles of the $q_{ij}$ and zeros of $Q_r$, the $r$th derivative term has strictly highest pole order, impossible (also for $r=0$). Thus only boundedly many new poles can occur at each large $m$. But at $m=4n$ for prime $n$, Claim 1 gives $2(n-1)$ new poles, both square roots of every primitive $n$th root. This contradiction proves Claim 2.

**3. Formula class.** Use the field of meromorphic germs at a regular point. For each of $L$ unary applications $h(g)$ include $h^{(j)}(g)$ for $0\le j\le N$. All derivatives of the output through total order $N$ are algebraic over $\mathbb C(a,b)$ with these $L(N+1)$ elements adjoined. This follows inductively by the chain rule and implicit differentiation of minimal polynomials at algebraic steps (their derivatives in the algebraic variable are nonzero at the root in characteristic zero). The $\binom{N+2}{2}$ mixed derivatives must therefore be algebraically dependent for large $N$, contradicting Claim 2. This is the classical Ostrowski superposition argument.

## Verification

First attempt. The problem is open with `lean_status: pending` and no paired frozen statement. I checked the written disjunction only. There is no formal verification or independent review. As cancellation checks, $c_2=d_1/2$ and the height-two part of $c_4$ is $d_2(1+6d_1)^2/12$, with $1+6d_1=-2$ at $x=-1$. The loop cost and the use of $D$ prevent respectively extra paths at minimal order and leakage from higher coefficients in the linearization.

## Dead ends

Infinitely many prediction states alone do not preclude an elementary integral. Even a pole in $m_n$ could disappear in the entropy because lower moments feed back at the same order. The reversal identity resolves that issue. Specializing $a$ first loses the growing sets of poles, so this proof gives no arithmetic conclusion at rational pairs or exclusion of unrestricted multivariate special functions.

## References

- No prior attempt filenames. Repository search found related filter calculations in `hypotheses/universal-redundancy-nonmarkov-grammar-phase-transition.md` on coding redundancy.
- [Han and Marcus, Analyticity of Entropy Rate of Hidden Markov Chains](https://arxiv.org/pdf/math/0507235), v4, Theorem 1.1, checked for the analytic continuation step.
- [Zuk et al., From Finite-System Entropy to Entropy Rate for a Hidden Markov Process](https://orzuk.org/publications/IEEE_SigProc_HMP_ZDKA.pdf), abstract on expansion at the noiseless end. [Jurgens and Crutchfield, Shannon Entropy Rate of Hidden Markov Processes](https://link.springer.com/article/10.1007/s10955-021-02769-3), discussion around (4) and (13) on mixed states and Blackwell integration. Neither passage establishes a differential obstruction.
- [Ostrowski, On Dirichlet Series and Algebraic Differential Equations](https://arxiv.org/pdf/2211.02088), English translation, introduction on Theorems 2–4 for a different bivariate series.
- Web searches included “hidden Markov entropy rate binary symmetric high noise series coefficients”, “roots of unity D-finite”, “hidden Markov entropy rate differential transcendence”, and 2025–26 searches for Blackwell entropy algorithms. I also checked [Magland, 2026](https://arxiv.org/pdf/2609.18784), introduction on particle filtering for quantized Gaussian processes, a different model. I found no matching pole or PDE theorem in the material checked and make no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
