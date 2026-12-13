---
problem: single-duplication-sticky-channel
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

The finite-support assertion is false for every interior $p$. The unique optimizer has infinite support, and near either endpoint it uses an entire growing initial interval of lengths. Near certain duplication I also obtain the leading gain over independent fair bits.

## Approach

A rare longer run can announce its own presence through an output impossible under the old law. Its information gain dominates its linear cost. To quantify the optimizer near $p=1$, round the output length up after halving it. This recovers the input unless at least two bits failed to duplicate.

Use nats throughout, so $c=(\ln 2)C_{\mathrm{dup},1}(p)$. Write $W_n$ for the row at length $n$, $Q_P=PW$, $\mu_P=E_P L$, $I_P=I(L;S)$, and $c_N$ for capacity restricted to $L\le N$. Let $G_n=2^{-n}$ and $R=I_G/2$.

## Claims

1. **[proved]** Every finite law admits a strict improvement. In fact $c_{N+1}>c_N$, and for $N\ge2$,
   $$0<c-c_N\le \ln\left(1+\frac{e^{-c_N(N+1)}}{1-e^{-c_N}}\right).$$
   A unique finite-mean law $P^*$ attains $c$ and has infinite support.
2. **[proved]** Put $x=n\min(p,1-p)$. Uniformly as $x\downarrow0$,
   $$1-O(x\ln(1/x))\le e^{cn}P^*_n\le1.$$
   Thus every $n\le a/\min(p,1-p)$ is used for some absolute $a>0$.
3. **[proved]** As $q=1-p\downarrow0$, set $t=q^2\ln(1/q)$ and $f_n=3n-n^2$. Then
   $$\ln2-R\sim 2t,\qquad c-R\sim12t^2,\qquad
   \sum_{n\ge1}|P_n^*-G_n(1+t f_n)|=o(t).$$

## Details

**1. Strict gain and attainment.** For any law on $[1,N]$ of rate $r$, mix in $m=N+1$ with probability $u$. Write $B$ for the mixture flag and $d=W_m(S>2N)\ge p^m>0$. The new $I-r\mu$ equals $I(B;S)-urm$ by the chain rule. On $S>2N$ the posterior flag is certain, so averaging posterior divergence gives $I(B;S)\ge ud\ln(1/u)$. Take $u=\exp(-1-rm/d)$. Alternatively $m=2N+1$ gives disjoint outputs and $d=1$. Finite maxima exist by continuity, proving strict increase even from $c_1=0$.

For arbitrary finite-mean $P$, reveal a label $J$ equal to zero on $L\le N$ and to $L$ elsewhere. Then
$$I_P-c_N\mu_P\le H(J)-c_N E[J]\le\ln(1+\sum_{j>N}e^{-c_N j})$$
by conditioning and Gibbs' inequality. Divide by $\mu_P\ge1$. Also $c\le\ln2$ by comparison of $P$ with $G$.

At a finite optimum $P$ of rate $c_N$, mixing toward any allowed row gives $D(W_n\|Q_P)\le c_N n$, with equality on the support. Indeed an uncovered output gives the same flag gain as above. Otherwise the change in $I-c_N\mu$ is
$$u[D(W_n\|Q_P)-c_N n]-D((1-u)Q_P+uW_n\|Q_P),$$
with last divergence $O(u^2)$ by the chi-square bound since the row is finite. Average the inequality to get equality on active rows. Thus $P_n\le e^{-c_N n}$ since $Q_P\ge P_n W_n$.

For $N\ge2$ the common envelope $e^{-c_2 n}$ gives a pointwise convergent subsequence by diagonal extraction, preserving total mass and means. Output masses are bounded by $\sum_{n\ge s/2}e^{-c_2 n}$, so dominated convergence applies to output entropy (use $-z\ln z=O(\sqrt z)$) and to the average row entropy ($H(W_n)\le\ln(n+1)$). Hence the limit attains $c$. The output law determines the input law recursively since $W_n(n)=(1-p)^n>0$ and $S\ge L$. Output entropy is finite for every admissible law by $S\le2L$ and geometric comparison. Its strict concavity now makes $I-c\mu$ strictly concave. The same flag and divergence arguments apply at this unique optimum for every $n$, giving $Q=Q_{P^*}>0$ everywhere and $P_n^*\le e^{-cn}$.

**2. Initial interval.** Write $\epsilon=\min(p,1-p)$ and express the output as $dn+\sigma K$ with $K\sim\mathrm{Bin}(n,\epsilon)$, taking $(d,\sigma)=(1,1)$ for $p\le1/2$ and $(2,-1)$ otherwise. At $s=dn+\sigma k$, each competing error count $j$ determines at most one input $m$, with $m\le s\le2n$ and $|m-n|\le k+j$. Hence
$$e^{cn}Q_s\le 2^k\sum_{j\ge0}(4x)^j/j!=2^k e^{4x}$$
using $e^{c(n-m)}\le2^{k+j}$ and $\Pr_m(K=j)\le(2x)^j/j!$. At $k=0$ replace the $j=0$ term by $r_n=e^{cn}P_n^*$ as an upper bound. The row divergence inequality gives
$$0\le H(K)+E\ln(e^{cn}Q_S)
\le H(K)+x\ln2+4x+\Pr(K=0)\ln(r_n+e^{4x}-1).$$
Comparison with a geometric law of mean $x$ gives $H(K)\le(1+x)\ln(1+x)-x\ln x$, and $\Pr(K=0)\ge1-x$. Exponentiating proves the stated uniform bound.

**3. Optimization near certain duplication.** Define
$$b_n=E_{W_n}\ln\frac{Q_G(S)}{G_nW_n(S)},\quad
\delta=\ln2-R=E_G b_L/2,\quad a_n=\delta n-b_n.$$
Then $E_G a_L=0$. Expanding divergence about $Q_G$ gives, for the exponentially bounded laws used below,
$$I_P-R\mu_P=E_P a_L-D(Q_P\|Q_G). \tag{1}$$

For $0<q<1/2$, $0\le b_n\le C t n^3$ for an absolute $C$, and $b_n/t\to n(n-1)$ for fixed $n$. Indeed at $K=0,1$ the only competitors have length $n+j$, $j\ge1$, and at least two failures. Using $\ln(1+z)\le z$ cancels the true row probability, bounding the combined contribution by
$$\sum_{j\ge1}2^{-j}\binom{n+j}{2}q^2=O(n^2q^2).$$
On $K\ge2$ the logarithm is at most $n\ln(2/q)$ and the probability at most $\binom n2 q^2$. For fixed $n\ge2$, $\Pr(K\ge3)=O_n(q^3)$, while $Q_G(2n-2)\to G_{n-1}$ and $W_n(2n-2)\sim\binom n2 q^2$. Thus $K=2$ contributes $(2\binom n2+o(1))t$. For $n=1$ this event is absent.

Thus $\delta/t\to2$, $a_n/t\to f_n$, $|a_n|\le C' t n^3$ and $a_n\le\delta n$. The first four moments of $G$ are $2,6,26,150$ by differentiating $z/(2-z)$, so $E_G f_L^2=48$. Consequently
$$\ln Z=\ln E_G e^{a_L}=24t^2+o(t^2).$$
Indeed the Taylor remainder is bounded by $|a_L|^3 e^{\delta L}/6$ in absolute value. The tilted law $T_n=G_n e^{a_n}/Z$ has mean tending to two. By data processing $D(Q_T\|Q_G)\le D(T\|G)$, so (1) gives $(c-R)\mu_T\ge\ln Z$.

For the reverse bound let $h(s)=a_{\lceil s/2\rceil}$ and $U_s=Q_G(s)e^{h(s)}/Z'$ with $Z'=E_{Q_G}e^h$. Under $P^*$ or $G$, $\hat L=\lceil S/2\rceil\le L$ differs from $L$ with conditional probability at most $\binom L2 q^2$. Both input laws have a uniform exponential envelope for small $q$ since $c\ge R\to\ln2$. Hence
$$E|h(S)-a_L|+E|e^{h(S)}-e^{a_L}|
\le O(tq^2)E[L^5(1+e^{\delta L})]=o(t^2).$$
In particular $\ln Z'=\ln Z+o(t^2)$. The optimizer mean tends to two since $P_n^*\le e^{-cn}\to G_n$ and the envelopes have total mass tending to one. Substitution in (1) yields
$$(c-R)\mu_{P^*}=\ln Z'-D(Q\|U)+o(t^2).$$
The two bounds give $c-R\sim12t^2$ and $D(Q\|U)=o(t^2)$. By Pinsker the output laws differ by $o(t)$ in $\ell^1$. Rounding $Q$ gives $P^*$ up to $O(q^2)$ in $\ell^1$. Rounding $U$ gives $T$ up to $O(q^2)$ as well, since the unnormalized rounded weights differ from $G_n e^{a_n}$ in total absolute mass by at most $2E_G[e^{\delta L}\mathbf1_{\hat L\ne L}]=O(q^2)$ under the joint experiment. Finally $(T-G)/t\to G f$ in $\ell^1$ by the same exponential domination.

## Verification

The entry was open with no earlier attempt. It has `lean_status: pending` and no paired frozen Lean statement. This is an unverified mathematical disproof of the question as written. I checked the cost of the extra run explicitly, the single-length case, the missing two-failure event at length one, and the distinction between infinite and full support. The endpoints themselves give noiseless recovery and optimizer $G$. No numerical evidence is used.

Mitzenmacher [1, p. 74] already says input truncation lowers capacity. His conjecture on p. 75 concerns numerical closeness. I found no finite-attainment conjecture there. Searches for “sticky channel capacity single duplication optimal distribution infinite support”, “elementary duplication channel second order capacity expansion”, and “sticky channels capacity truncation error rate” located the sources below. I found no matching growing-prefix estimate or optimized gain coefficient there and make no priority claim.

## Dead ends

An infinite divergence for a truncated output only makes that dual bound vacuous. The flag argument gives a strict primal gain. Using data processing alone in (1) gives only an achievable rate. Rounding works for the converse because $q^2=o(t)$, but at fixed interior $p$ the rounding error need not be small. A closed form for $c(p)$ and the full pattern of support gaps remain unresolved here.

## References

- No prior files in this problem's attempt directory. For the geometric model I consulted Claim 4 of `attempts/binary-duplication-channel/2026-11-30-claude-opus-5-5-certified-bounds.md`, the optimizer argument in `2026-12-02-codex-sync-duplication.md` in that directory, and the source discussion in `2026-12-03-codex-attack-duplication.md` there.
- [1] M. Mitzenmacher, [Capacity Bounds for Sticky Channels](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf), IEEE Trans. Inf. Theory, 2008, Thm. 2.1 and §§III–V.
- [2] M. Cheraghchi and J. Ribeiro, [Sharp Analytical Capacity Upper Bounds for Sticky and Related Channels](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels), 2019, Remark 9 on full support, and [preprint §4](https://arxiv.org/pdf/1806.06218) on elementary duplication dual bounds.
- [3] M. Kovačević, [Exact Capacity Results for Sticky Channels](https://arxiv.org/pdf/2607.28281), 2026, Thm. 1 and results summary. A supremum over finite laws allows increasing cutoffs.
- [4] C. Bouette et al., [Capacity of Additive-Noise Sticky Channels](https://arxiv.org/pdf/2608.01433), 2026, introduction and Def. 1.1. Its additive noise is independent of run length.
