---
problem: anytime-capacity-bsc-feedback
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The limiting anytime exponent as the rate decreases to zero equals the three-message feedback exponent $F_3(q)$. A deterministic weighted cut gives a positive-rate inner bound with gap at most $O_q(\sqrt R)$ from this limit, uniformly even over individual input streams. The capacity curve below the cutoff remains open.

## Approach

I tried to match Sahai's uncertainty-focusing converse by protecting all old prefixes at once. Its zero-rate limit already exceeds a converse obtained by retaining just three possibilities for the first two bits. To reach that sharper limit, I adapt the Zigangirov bound in Nakiboğlu–Zheng (ISIT 2009, equations (18)–(22)). Weight each rival by the age of its first disagreement. A maximum cut balances these different rival weights simultaneously for every possible true prefix, and a moment recursion pays for the branching at each arrival.

## Claims

Write $p=1-q$, $L=\ln(p/q)$, $D=-\log_2(2\sqrt{pq})$ and
$$
F_3=-\log_2(p^{2/3}q^{1/3}+p^{1/3}q^{2/3}).
$$

1. **[proved]** For $\rho\ge1$, $0<s<1$, put
   $$
   A=p^{1-s}q^s+q^{1-s}p^s,\qquad
   B=(p^{1-s}+q^{1-s})\left(\frac{p^{s/\rho}+q^{s/\rho}}2\right)^\rho,
   \qquad E=-\log_2\max(A,B).
   $$
   Every $0<R<1$ and $0<\alpha<E-\rho R$ admit one deterministic causal code with a uniform bound $K2^{-\alpha(t-s_i)}$ on the probability of **any** error among the first $i$ bits, conditional on any fixed source stream.
2. **[proved]** No positive rate permits $\alpha>F_3$. For the problem's $\alpha^*(R)$,
   $$
   0\le F_3-\alpha^*(R)
   \le \frac{2L}{\sqrt{27\ln 2}}\sqrt R+O_q(R)
   \quad(R\downarrow0).
   $$
   Thus $C_{\rm any}(\alpha)>0$ for $0<\alpha<F_3$ and is zero for $\alpha>F_3$ (zero for no positive achievable rate).
3. **[proved]** Without feedback every positive rate requires $\alpha\le D/2<F_3$. Thus throughout $D/2<\alpha<F_3$ feedback changes zero anytime capacity to positive capacity.

## Details

**1. Streaming construction.** Let $k_t=\lfloor Rt\rfloor$, $b_t=k_t-k_{t-1}$, and $\eta=s/\rho$. At time $t$ the vertices are all $k_t$-bit strings. Given $y^{t-1}$, let $w_u$ be its channel likelihood under prefix $u$, computed recursively using only the bits available at each earlier use. For distinct $u,v$ with first difference $j$ set
$$
a_{uv}=2^{\alpha(t-s_j)/\rho}.
$$
Choose a maximum cut with edge weights $a_{uv}(w_uw_v)^\eta$, breaking ties deterministically. Send the side of the true vertex. Decode after the output by maximum likelihood over current strings, again with fixed ties. Both terminals know the cut from past outputs. No efficiency assertion is needed.

Fix the source stream, with current prefix $u$. Define
$$
H_t^-=\sum_{v\ne u} a_{uv}(w_v/w_u)^\eta,
$$
and $H_t$ by updating the likelihoods with $y_t$ using the same weights $a_{uv}$. Flipping $u$ cannot improve the cut, so at least half of $H_t^-$ comes from opposite-side rivals (divide incident weights by $w_u^{2\eta}$). Call this fraction $h$. Conditional on the past,
$$
\frac{\mathbb E[H_t^\rho\mid Y^{t-1}]}{(H_t^-)^\rho}
=p(1-h+h(q/p)^\eta)^\rho+q(1-h+h(p/q)^\eta)^\rho
\le\max(B,A).
$$
Indeed the expression is convex on $[1/2,1]$ with those endpoint values. With no rivals both moments vanish.

Every old rival has $2^{b_t}$ equal-likelihood extensions before the new output, and the true parent supplies $b_t$ fresh rivals of unit weight. Hence, with $H_0=0$,
$$
H_t^-=2^{b_t+\alpha/\rho}H_{t-1}+b_t.
$$
Minkowski gives $U_t=\|H_t\|_\rho\le 2^{b_t-(E-\alpha)/\rho}U_{t-1}+2^{-E/\rho}b_t$. Since $k_t-k_j\le R(t-j)+1$, iteration yields
$$
U_t\le 2^{1-E/\rho}\sum_{d\ge0}2^{-d((E-\alpha)/\rho-R)}=:M<\infty.
$$
If the decoded string is wrong through bit $i$, the winning rival first differs at $j\le i$ and its updated likelihood ratio is at least one. Thus $H_t^\rho\ge 2^{\alpha(t-s_i)}$ on this event. Markov's inequality gives $K=M^\rho$ simultaneously for all times and bits.

**2. Converse.** Any achievable positive rate gives a length-$n$ feedback code for three equiprobable messages by restricting the first two bits to three of their four values and fixing the remaining bits through time $n$ to a common suffix minimizing average error. Map an excluded estimate arbitrarily. For $n\ge s_2$ its error is at most $(8/3)K2^{-\alpha(n-s_2)}$ by conditioning and a union bound.

Here is a short justification of the needed three-message lower bound, using the exchange and tilt from the two related attempts below. At an output node let $d_i$ count mismatches for label $i$. Under uniform counting of output words, maximizing final ML success amounts to maximizing the expected reward $(q/p)^{\min_i d_i}$, up to a fixed factor. Each nonconstant question increments either one isolated count or both others, equiprobably under counting.

Isolating any minimum is optimal by induction on remaining uses. With one use, isolating a nonminimum or asking a constant question leaves a chosen minimum label minimal in both children, whereas isolating that minimum can only reduce the resulting minimum in stochastic order. For longer horizons, after a nonminimum or constant first question the same chosen minimum can therefore be isolated second by induction (integer gaps). These two fixed questions commute, preserving the multiset of grandchildren. Optimizing after the swapped first question can only help. Tied minima are equivalent by symmetry.

Under this rule, sort $d_1\le d_2\le d_3$ after each step. The geometric mean of the three likelihoods multiplies by $p^{2/3}q^{1/3}$ for a singleton increment and by $p^{1/3}q^{2/3}$ for a pair increment. Normalize these factors by their sum $2^{-F_3}$ to define a walk, with singleton probability $u>1/2$. The gap $X=d_2-d_1$ steps down with probability $u$ and up otherwise when positive, and goes to at most one at zero. Choose $c>1$ near one with $r=u/c+(1-u)c<1$. Then $\mathbb E c^{X_{t+1}}\le r\mathbb E c^{X_t}+c$, so $X_n$ is bounded by a fixed constant with probability at least $1/2$ uniformly in $n$. At each leaf the second likelihood divided by the geometric mean is $(q/p)^{d_2-(d_1+d_2+d_3)/3}\ge(q/p)^{X/3}$. Summing this discarded likelihood with prior $1/3$ gives optimal error at least $c_q2^{-nF_3}$ for some $c_q>0$. Comparison proves the converse.

**2. Matching limit.** Divide $A,B$ by $2\sqrt{pq}$ to obtain respectively
$$
\cosh((s-1/2)L),\qquad
\cosh((1-s)L/2)\cosh(sL/(2\rho))^\rho .
$$
At $s=2/3$ both unscaled factors tend to $2^{-F_3}$. For the stated refinement take $T=\tanh(L/6)$ and $s=2/3+L/(27T\rho)$, admissible for large $\rho$. Relative to $\ln(2^{-F_3})$, the log of $A$ changes by $LT(s-2/3)+O_q(\rho^{-2})$, and that of $B$ by $-LT(s-2/3)/2+L^2/(18\rho)+O_q(\rho^{-2})$, using $\ln\cosh x=x^2/2+O(x^4)$ at zero. Both changes are $L^2/(27\rho)+O_q(\rho^{-2})$. Take $\rho=L/\sqrt{27R\ln 2}$. Every strict interior exponent in Claim 1 also allows a slightly higher rate, giving the stated bound with the strict capacity convention.

**3. No feedback.** Fix $m$ and retain all $N=2^m$ prefixes with a common suffix as above. Their average block error is at most $mK2^{-\alpha(n-s_m)}$. Their codewords are now fixed. At most $N^2/4$ unordered pairs differ per coordinate, so some pair has distance $d\le nN/(2(N-1))$. Its equiprobable binary error is at least $\sqrt{q/p}(2\sqrt{pq})^d/[2(d+1)]$ by retaining the central binomial term with $\lceil d/2\rceil$ flips, counting ties at half weight. This includes $d=0$. Multiply by $2/N$ for a lower bound on block error, let $n$ grow and then $m$ grow. This gives $\alpha\le D/2$. Finally $\cosh^2(L/6)<\cosh(L/2)=2^D$, proving the strict gap.

## Verification

The problem is open with `lean_status: pending`. There is no frozen Lean statement. I checked the argument against the written arrival rule, per-bit criterion and strict definition of $\alpha^*$ only. In particular the cut uses pre-output likelihoods, a fresh sibling appears before its first channel use, and the converse fixes only a finite suffix for each horizon. All estimates are analytic. No independent review or formal verification.

## Dead ends

Sahai's symmetric focusing bound tends to $D>F_3$ at zero rate. Unweighted block balancing also fails to protect old bits directly. With two old parents of equal likelihood each splitting into two children, a balanced cut can split each sibling pair, leaving the old bit completely unobserved for that use. The age weights fix this issue, but the moment estimate charges $\rho R$ for replication. It does not decide capacity at $\alpha=F_3$ or give a matching positive-rate converse below it.

## References

- No earlier attempt for this problem. Related files in `attempts/bsc-feedback-reliability-function/` are `2026-12-07-codex-scheduled.md` (exchange) and `2026-12-03-codex-attack-feedback-bsc.md` (tilt and counterexample to the half prefactor in [Burnashev, Theorem 1, (11)](https://arxiv.org/pdf/2210.06751)). Only the exponent is needed here.
- [Nakiboğlu and Zheng, Upper Bounds to Error Probability with Feedback](https://users.metu.edu.tr/bnakib/aux/c/Upper_bounds_to_error_probability_with_feedback.pdf), §§III–IV. The scalar factors are theirs for fixed blocks. The streaming step here uses symmetric pair weights and a branching recursion.
- [Sahai, Why block length and delay behave differently if feedback is present](https://people.eecs.berkeley.edu/~sahai/Papers/FocusingBound.pdf), Theorems 3.2 and 3.5. The latter's harmonic combination is at most $E_0(1)=-\log_2((1+2^{-D})/2)\le D/2$. [Lalitha, Khina and Javidi, Causal Posterior Matching and its Applications](https://arxiv.org/pdf/2012.03492), (1)–(2) and Theorem 1, gives $\beta\le\psi(\lambda)/(1+\lambda)\le D/2$ by AM–GM and $0\le\lambda\le1$. Claim 1 exceeds both guarantees at sufficiently low rates.
- Also checked [Şimşek, Anytime Channel Coding with Feedback](https://people.eecs.berkeley.edu/~sahai/Theses/tunc_dissertation.pdf), Ch. 4 time-sharing results, [Guo and Kostina](https://par.nsf.gov/servlets/purl/10395716), §V and Fig. 5 on simulated anytime reliability, and [Yavas (2026)](https://arxiv.org/abs/2604.03038), abstract on variable-length feedback. Web searches included “anytime Zigangirov feedback”, “BSC feedback anytime capacity zero rate exponent 2026”, and “fixed-delay uncertainty-focusing 2025 2026”. I did not locate this streaming cut or matching limit in the sources checked. No priority claim.
