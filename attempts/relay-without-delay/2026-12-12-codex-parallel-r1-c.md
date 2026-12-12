---
problem: relay-without-delay
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Capacity is continuous even at first-hop support changes. The rational decision problem is equivalent to computing a finite horizon depending only on alphabet sizes and accuracy. For finite-field fading relays I obtain a finite-horizon cut formula, exact with relay state information and within a bounded number of bits in a broad class without it. A fixed binary-field example requires horizon asymptotic to $(2/\pi)4^j$ for error $2^{-j}$.

## Approach

Write $Z=Y_1$, $A=X_1$ and $W(z,y|x,a)=W_1(z|x)W_2(y|x,a,z)$. In bits let $B_n$ maximize $I(X^n;Y^n)$ over input laws and deterministic instantaneous strategies, $B_0=0$, and $L_N=\max_{1\le n\le N} B_n/n$. I tried to bound $C-L_N$ uniformly. A change in $Z_i$ can propagate to all later actions. Revealing the observations at exceptional times allows those times to be deleted. To test possible convergence rates I then sought a family where a cut can change sides partway through a block.

## Claims

1. **[proved]** For any two such joint laws on common alphabets and $0\le d\le1$,
   $$C((1-d)W+dV)\le (1-d)C(W)+d\log_2(|Z||Y|).$$
   The same holds for $L_N$. Both are continuous on the entire channel polytope.
2. **[proved]** At fixed sizes $L_N\to C$ uniformly over all real channels. The frozen Statement is equivalent to existence of a computable $N(|X|,|A|,|Z|,|Y|,j)$ ensuring $C-L_N\le2^{-j}$ simultaneously on this whole polytope.
3. **[proved]** For the linear channels below the expected minimum over prefix cuts, in bits, equals $B_n$ with relay state information. Without that information its excess over $B_n$ is at most $\log_2(n+1)$, and is bounded independently of $n$ whenever the two cut ranks differ with positive probability.
4. **[proved]** On the example below $C=1$, $C-L_N\sim\sqrt{2/(\pi N)}$, and the optimal log message count at fixed average error $\epsilon\in(0,1)$ is
   $$n-\sqrt n\,\Phi^{-1}(1-\epsilon/2)+O_\epsilon(1),$$
   with $\Phi$ the standard normal cdf.

## Details

**1. Deleting uses.** As in the December 3 attempt, $C=\sup_n B_n/n$. Resetting the strategy and coding on the induced DMC achieves each strictly smaller positive rate. Padding fewer than $n$ uses and keeping the best messages with rate slack gives the prescribed floor for every large length. Fano gives the reverse inequality, and one message handles zero.

Choose the component independently each time. Reveal the set $J$ of $V$ times, independent of the input. For fixed $J$ write $G=J^c$. Reveal $Z_J$ first, then read $Y_G$, then $Y_J$. The first and last information terms cost at most $|J|\log_2(|Z||Y|)$ together. Conditional on $Z_J=z_J$, the middle term is at most $B_{|G|}(W)$. The first-hop law is action independent, so conditioning only reweights the input law. On $G$ insert the fixed exceptional observations into the old relay history at their scheduled times. Summing out $Y_J$ leaves exactly the $W$ product with this causal strategy, depending on the input only via $X_G$. Averaging and bounding $B_{|G|}$ by $|G|L_N$ for $n\le N$ proves both inequalities.

The polytope consists of stochastic joint rows with $Z$ marginal independent of $a$. Every such law factors, with arbitrary second rows on null events. If $W'\ge(1-d)W$ entrywise, the normalized residual belongs to this polytope for $d>0$. For fixed $W$, nearby $W'$ admit $d\to0$ by taking the maximum relative drop over positive entries. This proves upper semicontinuity. Each $B_n$ is continuous by finite strategy enumeration and compact input optimization, so the supremum gives lower semicontinuity.

**2. Effectivity.** Uniform convergence follows by Dini's theorem. To make the implication from the rational machine explicit, put $\eta=2^{-j}/5$ and choose rational $0<d<1$ with $d\log_2(|Z||Y|)<\eta$. Enumerate rational polytope points $P$ and compute rational upper bounds $u_P$ within $\eta$ of $C(P)$ by the December 3 threshold mesh. Rational factorization and row denominator clearing give the frozen weights. On the relatively open sets
$$O_P=\{W: W_e>(1-d)P_e\text{ for every entry with }P_e>0\}$$
we have $C(W)\le u_P+\eta$. For each $W$ there are arbitrarily near rational $P$ with identical support and $W\in O_P$ by rational density on its face. By continuity we can thus cover the polytope by sets
$$O_P\cap\{W:L_N(W)>u_P+\eta-2^{-j}\}$$
with varying $P,N$. Enumerate rational open boxes certified inside these sets relative to the polytope. For the strict lower test a single rational input law and strategy suffice, using interval evaluations of the finite sums and continuous $-t\log_2 t$ including at zero. These boxes exhaust the sets. Finite coverage is decidable by rational linear feasibility on the complement. Compactness makes the search terminate, and the largest $N$ used works everywhere. Conversely the uniform horizon and finite DMC optimization to combined error strictly below $1/\mathrm{prec}$ give the required halting answer even inside the gap.

**3. Finite-field cuts.** Over $\mathbb F_q$ take independent identically distributed finite states $S_i$ independent of the input. With matrices of fixed sizes indexed by state, let
$$Z=U_S X,\qquad Y=(S,D_S X+R_S A).$$
For the informed variant append $S$ to $Z$. Both laws factor by taking the marginal and conditional rows, rational for rational state probabilities. Write
$$a_i=\operatorname{rank}\begin{bmatrix}U_i\\D_i\end{bmatrix},\quad b_i=\operatorname{rank}[D_i\ R_i],\quad
K_n=\min_{0\le t\le n}\left(\sum_{i\le t}a_i+\sum_{i>t}b_i\right),$$
where subscripts denote realized matrices. Given the states, the first $t$ outputs are determined by the first $t$ pairs $(U_iX_i,D_iX_i)$ for any relay. Each later output has at most $q^{b_i}$ values. Thus at most $q^{K_n}$ output words are possible, giving $B_n\le\mathbb E K_n\log_2 q$.

With state information choose linear relay maps online. After $i-1$ uses let the destination rows have rank $r$, and together with all relay observation rows rank $T=\sum_{j<i}a_j$ (subtract relay contributions using those observations). At use $i$ change output basis to put $R_i$ in its first $c=\operatorname{rank}R_i$ coordinates, with full row rank there. The other coordinates add $b_i-c$ independent dimensions to the destination, on fresh input coordinates. Modulo this enlarged destination span, let $H$ be the span of available relay rows through $i$. The first $c$ direct rows can each be shifted arbitrarily in $H$. Together with $H$ they span dimension $m=T+a_i-r-(b_i-c)$. If their rank modulo $H$ is $l$, row-reduce to $l$ independent representatives and $c-l$ rows in $H$. Replace the latter by as many independent vectors in $H$ as possible and zeros thereafter, undoing the row operations. This realizes $\min(c,m)$ dimensions over any field. The new destination rank is therefore $\min(r+b_i,T+a_i)$, exactly the recursion for $K_i$ starting at zero. All choices use only matrices through $i$. Uniform independent inputs give equality.

Without relay state information choose independent uniform linear maps from the entire observation prefix to each action, fixed after random coding. For fixed states let $r_n$ be the resulting transfer rank. A uniform input has zero output vector (excluding states) with probability $q^{-r_n}$ given the maps. Split according to the length $t$ of the initial all-zero observation prefix. Through $t$ both $U_iX_i,D_iX_i$ must vanish. Thereafter, for each fixed input with that prefix length, actions are independent uniform vectors since the observation prefixes are nonzero. Dropping the first-nonzero requirement **after** replacing those actions by uniform vectors gives
$$\mathbb E_{\rm maps} q^{-r_n}\le\sum_{t=0}^n q^{-\sum_{i\le t}a_i-\sum_{i>t}b_i}.$$
Multiply by $q^{K_n}$, average states and use Jensen. Some fixed maps achieve a loss in bits at most
$$\log_2\mathbb E\sum_{t=0}^n q^{\min_{j\le n}F_j-F_t},\qquad F_t=\sum_{i\le t}(a_i-b_i),\quad F_0=0.$$
This is at most $\log_2(n+1)$.

For the constant bound, reverse the increments before $t$. The expectation inside the log is at most $(f^+*f^-)_n$, where $*$ denotes sequence convolution and
$$f^\pm_k=\mathbb E q^{-\max_{0\le j\le k}(\pm F_j)/2}.$$
Indeed the depth above the minimum is the maximum of the two independent side depths, hence at least their average. For either signed walk, splitting at the first maximum gives $f=g*u$, where $u_k$ is the probability of staying nonpositive through $k$ and $g_k$ the expected weight $q^{-\text{height}/2}$ on a strict record at $k$, counting time zero. Integer record heights strictly increase, so $\sum g_k\le(1-q^{-1/2})^{-1}$. Choose sign so $p=\Pr(F_1>0)>0$, interchanging the two sequences if needed. Then $p u^-_k$ is bounded by the probability of staying strictly positive for $k+1$ steps by prepending a positive step. Consequently $p(u^+*u^-)_n\le1$ by splitting a length $n+1$ walk at its last minimum (reverse the prefix). This gives loss at most $\log_2[1/(p(1-q^{-1/2})^2)]$.

In both models $C=\min(\mathbb E a,\mathbb E b)\log_2 q$ as in the first-order cut formula of Lim–Kim–Chung. Indeed $K_n=\sum b_i+\min_{0\le t\le n}F_t$. Replacing $F_t$ by its mean changes the minimum by at most $\max_{t\le n}|F_t-\mathbb E F_t|$, whose expectation is at most $2\sqrt{n\operatorname{Var}(a-b)}$ by Doob's $L^2$ inequality. Thus
$$0\le C-L_n\le 2\log_2 q\sqrt{\operatorname{Var}(a-b)/n}+\log_2(n+1)/n,$$
with the last term dispensable for the informed relay. The example below makes the order sharp.

**4. A fixed obstruction.** Take $q=2$, $X$ two bits, $U$ equally likely identity or zero, $D=0$, $R=[1]$, relay informed. Then $K_n=n-M_n$, where $M_n$ is the running maximum including zero of a simple symmetric walk. By reflection at the first hit of $k\ge1$,
$$\Pr(M_n\ge k)=\Pr(F_n\ge k)+\Pr(F_n>k)$$
for the walk $F$ above, since $-F$ has the same law. Thus $\mathbb E M_n=\mathbb E|F_n|-\Pr(F_n>0)\sim\sqrt{2n/\pi}$ by the CLT and bounded normalized second moments. Each finite gap is positive, so taking the smallest gap through $N$ preserves the asymptotic by bounding all sufficiently late terms below by $(\sqrt{2/\pi}-o(1))/\sqrt N$. Inverting gives the stated least horizon.

For $m$ messages and $h=\log_2 m$, conditional success is at most $\min(1,2^{K_n-h})$ by counting. With the rank-achieving relay and independent uniform codewords the conditional ensemble error is at most $\min(1,2^{h-K_n})$ by a collision union bound. Hence optimal average error differs from $\Pr(K_n<h)$ by $O(n^{-1/2})$ uniformly in $m$ by summing the two geometric tails using $\sup_k\Pr(M_n=k)=O(n^{-1/2})$ by reflection and the binomial atom bound. For $n-h$ near $\sqrt n\,\Phi^{-1}(1-\epsilon/2)$, reflection and Berry–Esseen give $2[1-\Phi((n-h)/\sqrt n)]+O(n^{-1/2})$. Shifting $h$ by sufficiently large fixed constants in either direction brackets $\epsilon$ since the normal density there is positive. Rounding message counts costs at most one bit.

## Verification

Hand checks only. The deletion proof conditions on relay observations before reading any destination outputs. Conditioning on the exceptional destination outputs too early could bias the retained noise. Empty retained blocks contribute zero. In the rank calculation the relay tracks subspaces, requiring no destination feedback. The collision split includes $t=n$, and the constant bound excludes the identically zero walk. No Lean resolution or numerical claims.

## Dead ends

The mixture inequality bounds an increase relative to a known base value. At a support boundary the reverse comparison can require $d=1$ for arbitrarily small perturbations. The finite-cover search still needs upper values at rational centers. Uniform convergence alone supplies no computable stopping criterion. The example rules out a general $o(4^j)$ horizon for $L_N$, leaving both general questions open.

## References

- Prior attempts consulted include `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md` (fixed first hop), `2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md`, `2026-12-03-codex-attack-relay-delay.md` (Claim 3, instance-dependent horizon), `2026-12-06-claude-opus-5-5-review-csi-exact.md`, `2026-12-08-claude-opus-5-5-orthogonal-delay-primitive-embedding.md` (asymptotic timing).
- El Gamal, Hassanpour and Mammen, [Relay Networks With Delays](https://isl.stanford.edu/~abbas/papers/Relay%20Networks%20with%20Delays.pdf), remarks following Theorem 2 on strategy alphabets. Checked [Ponniah v2, Theorem 4](https://arxiv.org/html/2609.15709v2) against [Shiu, §3](https://arxiv.org/html/2609.18727v1). The counterexample precludes relying on that general strictly causal formula.
- Lim, Kim and Chung, [Deterministic Relay Networks with State Information](https://web.eng.ucsd.edu/~yhk/pdfs/isit2009a.pdf), model and Theorem 2 on asymptotic expected cut ranks. Pakzad, Fragouli and Shokrollahi, [Coding Schemes for Line Networks](https://arxiv.org/pdf/cs/0508124), §II-A, and Dikaliotis et al., [On the Delay of Network Coding over Line Networks](https://arxiv.org/pdf/0910.3975), introduction and Theorem 1, discuss batch delay including the square-root phenomenon.
- Web searches on 2026-12-12 covered relay without delay computability, relay capacity continuity under channel perturbations, linear finite-field fading relay cuts, and second-order erasure line networks. The additional results here concern uniform effectivity and fixed-horizon mutual information and error, beyond first-order capacity or expected batch delay. I found no matching statements in the sources checked and make no priority claim.
