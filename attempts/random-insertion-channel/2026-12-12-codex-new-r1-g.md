---
problem: random-insertion-channel
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The literal computability criterion already follows from block bounds. I sharpen the block penalty and derive endpoint expansions for the channel that always transmits the original bit. Near zero the optimized rate beats fair independent input at quadratic order, while near one they agree through cubic order. In particular, at either endpoint the capacity is $1+q\log_2 q+(c-\log_2 e)q+O(q^2)$ for distance $q$ to that endpoint. The linear coefficient near zero contradicts Tegin–Duman's arXiv v4 and confirms a prior repository conjecture.

## Approach

Condition on the input and compare two possible parses of the same output prefix. Swapping their tails when they meet bounds how much later output can change the first mask bit's entropy. To optimize over arbitrary inputs, transfer this local entropy to a sum of functions of the output and charge its fluctuations against the output entropy deficit.

## Claims

Use bits, binary entropy $h$, and $C=C_{\rm ins}$. Write $p_1(q)=q$, $p_2(q)=1-q$ and $I_b(q)$ for the fair iid information rate at $p_b(q)$. Put $L=\log_2(1/q)$ and
$$
c=\sum_{j\ge1}j2^{-j-1}\log_2 j.
$$

1. **[proved]** For $n\ge2$, let $J_n$ be maximum block mutual information in bits. Then
   $$
   0\le J_n/n-C(p)\le [H(\mathrm{Bin}(n,p))-p(1-p)]/n.
   $$
2. **[proved]** For both $b$, $I_b(q)=1-h(q)+a_b(q)$ where $a_b$ is analytic at zero, $a_b(0)=0$, $a_b'(0)=c$. The finite polynomials below give exponentially convergent formulas for every fixed Taylor coefficient.
3. **[proved]** As $q\downarrow0$,
   $$
   C(q)=I_1(q)+\tfrac{\ln 2}{2}Vq^2+O(q^3 L^5),\qquad
   0\le C(1-q)-I_2(q)=O(q^4 L^5).
   $$
   Here $V>0$ is the sum over integer lags of the covariances of $F(R_i)/2$ on a two-sided fair iid string, where $R_i$ counts consecutive equal bits starting at $i$ (including $i$) and $F(r)=(r+1)\log_2(r+1)-r\log_2 r$, with $F(0)=0$.

## Details

**Block bounds.** Reveal each block length for the upper bound, using subadditivity of output entropy and conditional independence. For the lower bound concatenate independent optimizing blocks. Erasing their length vector $B$ costs $H(B\mid Y)-H(B\mid X,Y)$. At each cut keep the two adjacent input sites, disjoint across cuts. Further reveal all outside masks and the total insertions in each pair. The remaining pairs parse independently since their lengths are known. For input $xy$ and one insertion, the two equally likely masks give $xUy$ and $xyU$ with a fair bit $U$. Their output laws overlap only on $xyy$, of mass $1/2$ under each. Only there does the cut remain ambiguous, by one bit. The cumulative cut lengths recover these choices given the revelations, giving $2p(1-p)/2$ bits per cut as a lower bound on the conditional entropy. For $d$ blocks, $H(B\mid Y)\le dH(\mathrm{Bin}(n,p))$. Divide by total input length and pass to the limit.

For computable $p$ (e.g. $1/2$), choose $n$ with $\log_2(n+1)/n$ below half the requested tolerance. Maximize over a rational simplex mesh of total variation radius $\delta$ with $h(\delta)+(4n+2)\delta$ below a quarter tolerance, $\delta<1/2$. This bounds mutual information error by entropy continuity on the output alphabet of size below $2^{2n+1}$ and linearity of conditional entropy. Evaluate the finite list within a quarter tolerance. This gives arbitrary precision at exponential or worse cost.

**Local entropies.** Fix $b$ and call an emission of length different from $b$ a defect. Let $A$ be the iid Bernoulli($q$) defect mask, $S=|Y|$, and $U$ the fair product law of the indicated length. For any input,
$$
I(X;Y)=n(1-h(q))+H(S)+H(A\mid X,Y)-D_Y,\qquad
D_Y=\mathbb E_S D(P_{Y\mid S}\Vert U_S)\le D(P_X\Vert U_n).
$$
Indeed the mask and inserted bits have entropy $nh(q)+np$, the inserted bits are recovered given $X,Y,A$, and fair input gives fair output conditional on length. The inequality is data processing.

For fixed $m$-bit input $x$ and its output $W$, set
$$
g_m(x)=H(A_1\mid W,x),\qquad f_m(x)=H(A_1\mid W_{1:m},x).
$$
Write $S_t(x)$ for the sum of a local function $t$ over all complete consecutive windows. The entropy chain rule gives
$$
\mathbb E S_{g_m}(X)\le H(A\mid X,Y)\le \mathbb E S_{f_m}(X)+m.
$$
Past masks locate the current output start. Revealing the next $m$ inputs' output length isolates their output, and retaining just the next $m$ output bits gives the opposite bound. In particular $g_m\le g_{m+1}\le f_m$ on extended words. Since $|W|$ determines the defect count $K$,
$$
g_m(x)=\sum_{k=0}^m {m\choose k}q^k(1-q)^{m-k} H(A_1\mid W,x,K=k),
$$
where masks at fixed count are uniform. This specifies finite polynomials by enumeration.

**Localization under fair input.** Uniformly for $0\le q\le q_0=2^{-128}$,
$$
0\le\mathbb E_U(f_m-g_m)=O(2^{-m/8}).
$$
Given $x$ and the prefix of $m$ output bits, sample two independent conditional histories including inserted bits. At the first equal cumulative output length after $j$ inputs, $1\le j\le k=\lfloor m/2\rfloor$, swap their remaining histories. This involution preserves product weights and the prefix, retains the first mask bits and exchanges the output suffixes. Thus the conditional joint law of the first bit of the mask and output suffix differs from the product of its marginals in total variation by at most the conditional probability of no meeting. Indeed on meeting, the joint pair and the cross pair have identical restricted laws.

Averaged over fair inputs and prefixes, either history has more than $m/64$ defects with probability at most $2^m q^{m/64}$ per history. Otherwise the second mask has at most $2^{mh(1/64)}$ possibilities. Fix the first mask and a candidate second mask with no meeting. In the first output, genuine positions for input indices $2,\ldots,k+1$ must match the bits at the candidate genuine positions, all within the prefix except possibly index $k+1$ when $m$ is even (drop that index). Each comparison joins distinct positions. The two lists are strictly increasing and one stays strictly ahead since length differences change by at most one. The directed comparisons therefore form disjoint paths, with no repeated edge. The first output conditional on its mask is iid fair, so these comparisons cost at least $k-1$ independent equalities. A union bound gives average no-meeting probability $O(2^{-m/4})$. The entropy gap is bounded by $h$ of the average conditional total variation for large $m$, by coupling binary mask bits at each fixed suffix and applying Jensen. This proves localization.

For fair input $D_Y=0$ and $H(S)\le\log_2(n+1)$. Consequently $a_b=\lim_m\mathbb E_U g_m$ by the chain bounds, first taking $n\to\infty$ and then $m\to\infty$. For analyticity, $g_{m+1}-g_m$ is the mutual information between $A_1$ and $A_{m+1}$ given the full output and fixed input of length $m+1$ (revealing the last mask strips its emission). It has nonnegative Bernstein coefficients by conditioning on total count, already determined by length. Thus for complex $|z|\le q_0$ its fair expectation in modulus is at most
$$
[(1+q_0)/(1-q_0)]^{m+1}\mathbb E_U(g_{m+1}-g_m)(q_0).
$$
The increments are summable exponentially, also coefficientwise by Cauchy's formula.

**Linear term.** At one defect, compatible locations are equiprobable. Group outputs compatible with a defect at site one by their number $M$ of compatible sites. Each such output has $M$ times its site-one weight, so $g_m'(0)=\mathbb E[M h(1/M)\mid\text{defect only at one},x]$. For $b=1$ the inserted bit must match the initial run of $x_{2:m}$ to move right, giving $M=1+R$ if it matches and $1$ otherwise, where $R$ is that run length. Hence the derivative is $F(R)/2$. For $b=2$ moving the unique short emission to $j$ requires precisely $U_i=x_i$ for $2\le i\le j$, with $U_i$ the original inserted bits. Then $M-1$ counts initial successes in $m-1$ fair trials, independently of $x$. Both averaged derivatives tend to $\frac12\sum_{r\ge1}2^{-r}F(r)=c$ by telescoping (empty suffix gives zero).

**Optimization.** Take $m=\lceil 160L\rceil$, sending $n\to\infty$ first. Center functions under fair input, denoting centering by a tilde. We use $\|\widetilde f_m-\widetilde g_m\|_2=O(q^{10})$ by localization and boundedness, and
$$
g_m=qg_m'(0)+O(m^2 q^2)
$$
uniformly by the count formula. The lower bound on $C-1+h(q)$ is
$$
\mathbb E_U g_m+\liminf_{n\to\infty}n^{-1}\log_2\mathbb E_{U_n}2^{S_{\widetilde g_m}},
$$
by the entropy identity and optimizing against input divergence (tilt the fair law proportionally to the exponential).

For a centered function $t$ of $r$ bits let $B_b t$ read $t$ at stride $b$ on $1+b(r-1)$ bits starting at the first. Define $Tt$ on $2r$ input bits as the conditional expected sum of $B_b t$ starting at each output position emitted by the first input. There is always enough output. Thus $\mathbb E S_{B_b t}(Y)=\mathbb E S_{Tt}(X)+O(r\|t\|_\infty)$ by grouping starts. On the mask with no defects this operator gives $t$ on the input prefix, since any extra start reads only fair inserted bits in expectation. For every fixed mask the output on fair input is fair, so $T$ preserves centering. With $E=T-\mathrm{Id}$ (extend by ignoring trailing bits),
$$
\|Et\|_s\le 6rq\|t\|_s,\qquad s=2,\infty,
$$
since the probability of any defect is at most $2rq$ and, for each fixed mask, conditional expectation contracts both norms for each of at most two starts. Padding $t$ on the right does not change $Tt$ except for padding, so these operators compose on local functions. Set
$$
t=\widetilde f_m,\qquad v=B_b(t-Et+E^2t).
$$
Then $\mathbb E S_v(Y)$ equals $\mathbb E S_t(X)$ up to $O(n(mq)^3h(q))+O_q(1)$ since $(\mathrm{Id}+E)(\mathrm{Id}-E+E^2)=\mathrm{Id}+E^3$ and $0\le f_m\le h(q)$. Applying the entropy variational inequality conditional on $S$ now gives
$$
C-1+h(q)\le \mathbb E_U f_m+
\limsup_{n\to\infty} n^{-1}\mathbb E_S\log_2\mathbb E_{U_S}2^{S_v}
+O(q^4 L^4).
$$
This step keeps the actual length law. Both means differ from $a_b$ by $O(q^{20})$.

For $b=2$ the derivative is constant, so $\|v\|_2=O(m^2q^2)$, $\|v\|_\infty=O(h(q))$. For a centered function $w$ of range $r=O(m)$ with $r\|w\|_\infty=o(1)$, grouping window starts modulo $r$ and applying Hölder gives
$$
N^{-1}\log_2\mathbb E_{U_N}2^{S_w}\le r^{-1}\log_2\mathbb E_U2^{rw}=O(r\|w\|_2^2)
$$
by independence within groups and Taylor expansion. Since $S\le2n$, this proves the high-insertion estimate.

For $b=1$ use the sharper expansion, with $M=\|w\|_\infty$,
$$
N^{-1}\log_2\mathbb E_{U_N}2^{S_w}
=\tfrac{\ln 2}{2}\sum_{j\in\mathbb Z}\mathrm{Cov}_U(w_0,w_j)
+O(r^2M^3)+o_N(1),
$$
where subscripts shift the window. To see uniformity, group $r$ successive starts into block sums $Z_i$ of size at most $rM$. Sets of blocks separated by a skipped block are independent. Write $P_j=\mathbb E\exp(z\sum_{i=1}^j Z_i)$, $P_{-1}=P_0=1$. Expanding by the final consecutive string of selected factors yields
$$
P_j=P_{j-1}+\sum_{k=1}^j P_{j-k-1}\mathbb E\prod_{i=j-k+1}^j(e^{zZ_i}-1).
$$
On $|z|\le1/(20rM)$ each factor has modulus below $1/10$, so induction gives $|P_j/P_{j-1}-1|\le\sum_{k\ge1}(2/10)^k<1/2$. The analytic log ratios are bounded there. Cauchy's estimate at $z=\ln 2$ bounds the tail after degree two by $O((rM)^3)$ per block. The linear term vanishes and the variance per site tends to the displayed covariance sum. Zero functions are immediate.

For both $w=\widetilde g_m$ and $w=v$ at $b=1$, the $L^2$ distance to $q\widetilde{g_m'(0)}$ is $O(m^2q^2)$ by the operator bounds. Thus the covariance sums equal $q^2V+O(m^3q^3)$ by Cauchy–Schwarz over $O(m)$ lags. Indeed the run score has bounded second moment and truncating at $k$ incurs $O((k+1)2^{-k/2})$ in $L^2$ by geometric tails, also bounding distant covariances by truncation to independent windows. Its covariances are nonnegative since the scores increase in the independent adjacent-equality indicators (condition on one indicator at a time), and the variance is positive. Finally $M=O(h(q))$ and the upper expansion has length multiplier $\mathbb E S/n=1+q$. The two bounds agree to the stated order.

## Verification

The entry is open with `lean_status: pending`. There is no frozen statement to check. I used the written Bernoulli law, including an insertion opportunity after the final bit. No formal or independent verification is claimed. The calculations are analytic. I checked the empty suffix, the two choices at a cut, the possible prefix overrun, and the extra output start when $b=2$. The path count uses independence only after averaging over fair inputs. The converse transfers $f_m$ itself before using that average.

Tegin–Duman v4 (15) gives $-\log_2 e+3c/2$ after telescoping, whereas the result here gives $-\log_2 e+c$. In (54) they sum over runs. Equation (71) averages per run, and (77) uses the result per input bit. Fair iid input has run density $1/2$ by the adjacent-change law, so that conversion needs a factor $1/2$. This accounts for the discrepancy. This comparison is limited to the author version.

## Dead ends

The block procedure meets literal computability but its interval stays nonzero at each fixed block size. Optimizing the first derivative alone also fails near $p=1$ because it is identical for every word. I have no closed interior value, efficient general evaluation, fourth-order optimization near one, or solution for geometric insertions.

## References

- No earlier file in `attempts/random-insertion-channel/`. In `attempts/insertion-deletion-channel/`, `2026-12-06-claude-opus-5-5-low-noise-constant-check.md` conjectured the corrected simple-channel coefficient. `2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md` and `2026-12-08-codex-scheduled.md` treat Gallager replacements. Related methods include `attempts/deletion-channel/2026-12-02-codex-cat-sync.md` on cuts and `attempts/deletion-channel-small-d-asymptotics/2026-12-03-codex-next-deletion.md` on finite-block perturbation.
- B. Tegin and T. M. Duman, <https://arxiv.org/html/2411.14771v4>, §§II–IV, especially Theorem 3, Lemmas 8 and 10 and the equations above. Also checked Theorem 1, (1)–(2) in <https://arxiv.org/pdf/2504.14035>.
- R. Venkataramanan, S. Tatikonda and K. Ramchandran, <https://arxiv.org/pdf/1102.5112>, §IV model and first achievable bound ($\alpha=1/2$ here). M. Cheraghchi and J. Ribeiro, <https://arxiv.org/pdf/1910.07199>, convergence discussion after Theorem 5 for the standard block comparison.
- Searched for synchronization channel capacity convergence and computability, simple insertion capacity at high insertion probability, second-order small-insertion expansions, posterior alignment decay, and Tegin–Duman errata. I found no matching two-endpoint optimization in those sources. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
