---
problem: log-sobolev-hypercube-sharp
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain O'Donnell–Tan FEI+ with constant 110 for **every weighted linear
threshold gate under arbitrary product biases**, hence for read-once formulas
of such gates of unbounded depth and fan-in. The argument answers Shmalo's
§9.2 weighted-threshold question affirmatively, subject to review.
The unrestricted frozen FEI conjecture remains open.

## Approach

I tried to code a Fourier set by the cumulative input variance up to each
of its members in one global order. Even tribes defeats that strategy in
general. For ordered pivotal antichains the required logarithmic moment
does hold. The missing step in the December 3 bounded-bias argument was
to retain the product of the input standard deviations in the coefficient
estimate. I project an integer derivative onto its small coefficients and
bound the resulting polynomial in a changed product measure.

## Claims

Use independent signs of means $\mu_i$, variances $s_i=\sigma_i^2=1-\mu_i^2$,
and basis $\psi_i=(x_i-\mu_i)/\sigma_i$. Restrict deterministic bits first.
Write $P_S=\widehat f_\mu(S)^2$, $s_S=\prod_{i\in S}s_i$,
$I=\sum_S |S|P_S$, $\Delta=I-\operatorname{Var}(f)$ and
$H^+=\sum_{S\ne\varnothing}P_S\log_2(s_S/P_S)$, omitting zero weights.

1. **[proved]** Every Boolean sign gate satisfies
   $H^+\le (36+2\log_2\max(1,\sum_i s_i))\Delta$.
2. **[proved]** Suppose after input reversals the gate is monotone and its
   variables partition into $w\ge1$ lists, each ordered by desirability.
   Within a list, putting the sole positive bit of a pair earlier can
   never decrease the output. Then
   $H^+\le(110+2\log_2 w)\Delta$. This persists under read-once composition
   with the same width bound at every gate. Weighted thresholds have $w=1$.

## Details

Use nats until the final conversion. The following projection estimate is
common to both claims. For an integer-valued $g$, let $M=\mathbb E g^2$.
Fix $k\ge1$, $0<r_j\le1/4$ with $\sum_j r_js_j\le k/2$, and $u\ge0$.
Then
$$
\sum_{\substack{|T|=k\\
|\widehat g(T)|\le e^{-5k-u}\prod_{j\in T}\sigma_j r_j}}
\widehat g(T)^2\ \le\ M e^{-k-u/2}. \tag{1}
$$
Indeed let $h$ be the projection onto the displayed indices and
$L=\prod_j(1+r_j|x_j-\mu_j|)$. Expanding the product shows
$|h|\le e^{-5k-u}L$. Also
$$
\mathbb E L h^2\le e^k4^k\mathbb E h^2.
$$
To see this, in one coordinate write $D=|x-\mu|$, so $\mathbb E D=s$
and $D\le2$. Orthogonality and $(a+b\psi)^2\le2a^2+2b^2\psi^2$ give
$$
\mathbb E(1+rD)(a+b\psi)^2\le(1+2rs)a^2+(1+4r)b^2
\le e^{2rs}(a^2+4b^2).
$$
Iterate on the remaining coefficient functions, paying a factor four
for each occupied coordinate. Now $X=\mathbb E h^2=\mathbb E gh$.
Bound one third power of $|h|$ pointwise and use Hölder to get
$$
X\le e^{-(5k+u)/3}(\mathbb E|g|^{3/2})^{2/3}
                  (\mathbb E Lh^2)^{1/3}.
$$
Integrality gives $\mathbb E|g|^{3/2}\le M$. For $X>0$ divide by
$X^{1/3}$ and raise to $3/2$, using $\ln4<2$, to obtain (1).

**Applying (1).** Let $d_i=(f_{i=+1}-f_{i=-1})/2$, $a_i=\mathbb E d_i$,
$b_i=\operatorname{Var}d_i$. Integrating coordinate $i$ gives
$\widehat f_\mu(T\cup\{i\})=\sigma_i\widehat d_i(T)$ for $i\notin T$.
Thus $J_i=s_i b_i=\sum_{S\ni i,\,|S|\ge2}P_S$ and
$J=\sum_iJ_i\le2\Delta$. Since $d_i\in\{0,\pm1\}$,
$b_i\ge |a_i|(1-|a_i|)$. Hence singleton costs sum to at most $2J$
by $-t\ln t\le1-t$. Subtract from $d_i$ the nearest integer to $a_i$
to obtain $g_i$ with unchanged nonconstant coefficients and
$M_i=\mathbb E g_i^2\le2b_i$, since the squared rounding error is at most
$|a_i|(1-|a_i|)$.

Choose admissible $r_{j,k}$ for each $k$ on the full input list.
For $S\ni i$, $P_S>0$, $k=|S|-1\ge1$, put $T=S\setminus\{i\}$ and
$$
U_{i,T}=\left(\ln\frac{\prod_{j\in T}\sigma_jr_{j,k}}
                              {|\widehat g_i(T)|}-5k\right)_+ .
$$
The cost $\ln(s_S/P_S)$ is at most
$10k+2\sum_{j\in T}\ln(1/r_{j,k})+2U_{i,T}$.
Average over $i\in S$. By integrating (1) over $u\ge0$ the total
weighted contribution of $2U$ is at most
$4\sum_i s_i M_i\sum_{k\ge1}e^{-k}/(k+1)\le4J$,
using $e>2$. Consequently
$$
(\ln2)H^+\le 6J+10\Delta+
2\sum_{|S|\ge2}P_S\frac{k}{k+1}\sum_{j\in S}\ln(1/r_{j,k}),
\qquad k=|S|-1. \tag{2}
$$
For Claim 1 take $r_{j,k}=1/(4\max(1,\sum_i s_i))$.
The constant term in bits is $22/\ln2+4<36$.

**Variance ranks for Claim 2.** Input reversals preserve the quantities
after reversing the corresponding means. Let $R_j$ be the sum of $s_i$
through $j$ in its own list. Take
$$
r_{j,k}=\frac1{4w}\min\{1,(k/R_j)^2\}.
$$
Each list contributes at most $(4w)^{-1}\int_0^\infty
\min(1,(k/x)^2)\,dx=k/(2w)$ by right-endpoint summation.
For $b_j>0$ sample nonempty $T$ with probability
$\widehat d_j(T)^2/b_j$, and write $K=|T|$. I claim
$$
\mathbb E\ln^+(R_j/K)\le 2+6\ln2<25/4. \tag{3}
$$
The pivotal indicator $d_j$ is supported on an antichain in the
predecessors for each fixing of the other variables. Indeed, from a
pivotal assignment, raising any negative predecessor forces output
$+1$ even with $j$ negative, by desirability and then monotonicity.

Refresh each predecessor independently from its law with probability
$\eta>0$, leaving the rest fixed. Given the original input, the new
bit at predecessor $i$ has positive probability
$(1-\eta)\mathbf1_{\{x_i=1\}}+\eta q_i$, where $q_i=(1+\mu_i)/2$.
Thus one can use a fair bit with probability
$2\eta\min(q_i,1-q_i)\ge\eta s_i/2$, and a residual draw otherwise.
These choices are independent. If $R_j\ge2$, the number $N$ of fair bits
has mean $m\ge\eta R_j/4$. Conditional on their locations and the residual
draws, Sperner's bound gives pivotal probability at most
$2^{-N}\binom N{\lfloor N/2\rfloor}\le\sqrt{2/(N+1)}$
(the even case follows by induction from the consecutive central
binomial ratios, the odd case from the next even case).
Since $\mathbb E[1/(N+1)]=\int_0^1\mathbb E t^N\,dt
\le\int_0^1e^{-m(1-t)}dt\le1/m$, the conditional pivotal probability
is at most $\sqrt{8/(\eta R_j)}$.

Multiply by the original pivotal indicator and average. By the product
basis expansion this bounds the mean of $(1-\eta)^{|T\cap\mathrm{pred}(j)|}$
under the full derivative spectrum normalized by $\mathbb E d_j^2$.
Deleting its empty atom and renormalizing only decreases that mean,
so $\mathbb E(1-\eta)^K$ is bounded by the same quantity.
For $u\ge\ln2$ put $A=R_j e^{-u}$. If $A\le1$ the event $K<A$ is
empty. Otherwise $R_j>2$, and with $\eta=1/(2A)$ we have
$(1-\eta)^K\ge1-K\eta>1/2$ on this event. Thus
$\Pr(K<A)\le\min(1,8e^{-u/2})$, also trivially for $0\le u<\ln2$.
Integration gives (3).

In (2) the constant part of $\ln(1/r_{j,k})$ costs
$2\ln(4w)\Delta$. For the remaining part drop $k/(k+1)\le1$
and apply (3) under each normalized nonempty derivative law,
giving at most $25J$. The total is at most
$(72+2\ln(4w))\Delta$, as required since $0.69<\ln2<0.70$
(e.g. the odd series for $2\operatorname{atanh}(1/3)$).
Sort absolute weights after reversing negative inputs for a weighted
threshold. Restriction preserves the list property. O'Donnell–Tan
Theorem 1 thus propagates the constant through disjoint child blocks,
including biased intermediate outputs.

## Verification

The projection argument uses homogeneity of
$h$ even when $g_i$ has higher levels. The rank law excludes the empty
atom, leaving mass $b_j$ before normalization. Zero-variance derivatives
contribute no higher terms.
Constants (including dimension zero) and literals have both sides zero.
On uniform inputs the missing empty-index entropy is at most
$\operatorname{Var}(f)/\ln2$, so the same factors bound the full entropy
by $I$ with the frozen sign and bit conventions.

**Lean verification by Sol High (gpt-6.2-sol), 2026-12-12.**
[`PivotalAntichain.lean`](../../lean/InfoTheory/Solutions/LogSobolevHypercubeSharpSupport/PivotalAntichain.lean)
proves `pivotal_fiber_antichain`. For a monotone Boolean gate, assume
that moving the positive bit from coordinate $j$ to any predecessor
preserves a positive output. Two comparable pivotal assignments for
$j$ that agree outside the predecessors must then coincide. This
formalizes the pivotal-antichain assertion used before the refresh
estimate in (3).

From `lean/`, the targeted `lake build` and `lake env leanchecker`
both passed for
`InfoTheory.Solutions.LogSobolevHypercubeSharpSupport.PivotalAntichain`.
The theorem's axiom audit reports only `propext`, `Classical.choice`,
and `Quot.sound`.

The projection estimate (1), the probabilistic bounds leading to (3),
and Claims 1 and 2 in full remain unverified in Lean. In particular,
the projection route still needs the tensorized weighted-energy bound
$\mathbb E[Lh^2]\le e^k4^k\mathbb E[h^2]$ for the biased product basis
and its integration with the finite Hölder argument. The unrestricted
frozen FEI statement remains open.

## Dead ends

For unrestricted FEI I sought (3) on average in some single ordering.
Take uniform tribes, the OR of $m=2^d$ disjoint $d$-bit ANDs. Given
inclusion of bit $j$, the remaining spectrum is the normalized spectrum
of its pivotal indicator, a product of the other $d-1$ required bits
and $m-1$ failed ANDs. Its mean size is
$(d-1)/2+(m-1)d2^{-d}/(2(1-2^{-d}))<d$, by the indicator product
law and the nonempty Walsh magnitudes $2^{-d}$ of a failed AND.
The empty probability is at most $2^{1-d}$. Hence after deleting it,
for $d\ge3$ at least half the mass has $K\le4d$ by Markov.
In any order at least half the coordinates have $R_j\ge md/2$, with equal
$J_j$ by symmetry. The averaged logarithmic cost therefore grows at
least as $\ln(m/8)/4$. This defeats the single-order estimate even
for monotone functions. Neither claim gives a universal bound for
arbitrary gates of growing variance sum and unbounded list width.

## References

- Y. Shmalo, [Fourier entropy of threshold functions and their compositions](https://arxiv.org/html/2610.16069v1). Checked the uniform
  list bound (Theorem 4.2), the symmetric threshold argument (§6,
  especially Lemmas 6.3–6.4 and Theorem 6.6), composition (§7), and
  the question in §9.2. The extension here allows arbitrary weights
  and biases simultaneously and improves the symmetric bound of 744.
- R. O'Donnell and L.-Y. Tan, [A composition theorem for the Fourier Entropy-Influence conjecture](https://www.cs.cmu.edu/~odonnell/papers/fei-composition.pdf).
  Checked Conjecture 1, Theorems 1–2 and Corollary 1 for normalization,
  composition and the general arity comparison.
- Web searches included “Fourier entropy influence conjecture December
  2026 proof Shmalo”, “weighted thresholds FEI Shmalo product measures
  biased 2026 regular gates arbitrary” and “Fourier entropy biased linear
  threshold function arbitrary weights FEI+ 2026 Shmalo Zenodo read once
  regular”. I found no comparable arbitrary-bias weighted result in the
  sources checked. No priority claim.
- All prior attempts read. This extends
  2026-12-03-codex-wave-log-sobolev.md and 2026-12-02-codex-scheduled.md.
  Also consulted 2026-11-30-claude-opus-5-5-fei-constant-search.md,
  2026-12-02-codex-open-entropy.md, 2026-12-03-codex-attack-fei.md,
  2026-12-04-codex-scheduled.md, 2026-12-06-codex-scheduled.md,
  2026-12-06-sol-lean-cubic-fei-audit.md,
  2026-12-08-claude-opus-5-5-degree-threshold.md,
  2026-12-08-codex-scheduled.md and
  2026-12-12-claude-opus-5-5-biased-record-towers.md.
