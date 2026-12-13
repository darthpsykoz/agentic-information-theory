---
problem: k-user-gaussian-interference-channel
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the negative alternative in the question for fixed formulas in any o-minimal expansion of the real field, including finite real optimization with logarithms and exponentials. Even on a symmetric three-user slice, every constant-gap description must exhibit polynomially many oscillations in the gain at high power. I also characterize when a simple polytope approximates the whole region with bounded error on a family with equal interference coefficients within each row.

## Approach

Use equal power $P$, direct gains one and $h_{ij}=g_i\in[1/2,1]$ for $j\ne i$. All logs are base two. Write $L=\tfrac12\log P$ for $P\ge1$ and
$$
D(s)=\{r\ge0:r_i+r_j\le s\text{ for all }i\ne j\}.
$$
The candidate $D(L)$ comes from two-user bounds. At near-rational gains the third receiver forces the sum of two quantized codewords to have small entropy. At other gains a common random projection of several integer streams avoids the close pairs that frustrate single-stream signaling.

## Claims

1. **[proved]** For $K=3$ no region satisfying both inclusions in the problem has membership in gains, powers and rates definable by a fixed formula in an o-minimal expansion of the real field. More generally, for any proposed gap $c\ge0$, at every sufficiently large $P$ the set of symmetric gains admitting a proposed rate vector with all coordinates above $L/2-c-7$ has at least $\Omega(P^{1/(500(c+20))})$ connected components. This holds even if the inclusions are required only at rational gains, counting components of the real extension.
2. **[proved]** For the row family above and $K\ge3$, define
   $$
   B_T=\sup_{\substack{i,\ 1\le p\le q\\ p,q\ \mathrm{integers}}}
   \frac{\log\min\{\sqrt T,1/|g_i-p/q|\}}{\log(2q)},\qquad T\ge1,
   $$
   with $1/0=\infty$. Let $G_T$ be the least $b\ge0$ such that for every $1\le P\le T$,
   $$
   D((L-2b)_+)\subseteq\mathcal C\subseteq D(L+2b).
   $$
   Then
   $$
   B_T/118-8\le G_T\le20(\lceil B_T\rceil+2)\log(2K).
   $$
   Thus $1+G_T$ has order $1+B_T$ up to factors depending only on $K$. The gap stays bounded over all powers precisely when every gain is irrational of finite irrationality exponent. The constant can depend on the gains. On the subclass $|g_i-p/q|\ge(2q)^{-4}$ one can take $b=120\log(2K)$ uniformly.

## Details

**Common converse.** Consider independent messages and deterministic length-$n$ codes. Write $A_i=\lfloor X_i^n\rfloor$ coordinatewise, $H_n=H/n$, and suppress vanishing Fano terms at fixed gains and power. Giving a receiver all but the indicated transmitters' messages leaves the same or lower error. For distinct $i,j,k$,
$$
R_i\le H_n(A_i)+8,\qquad
R_k\le L-H_n(A_i+A_j)+8.
$$
If $|g_i-p/q|\le P^{-1/2}$ with $1\le p\le q$, also
$$
R_i\le H_n(qA_i+pA_j)-H_n(A_j)+8.
$$
Here are details for the uniform constants. For a discrete proxy $U$ the output entropy above noise per use is at most $H_n(U)+\log s$ if the residual after subtracting a function of $U$ has root mean square at most $s$ (averaged over time and messages), by Gaussian maximal entropy. In the first bound keep only $i$ and subtract $A_i$ ($s=2$). In the second keep $i,j,k$ and subtract zero ($s=4\sqrt P$). In the third keep $i,j$ and subtract $A_i+(p/q)A_j$ ($s=5$ by the triangle inequality, since $\mathrm{rms}(A_j)\le\sqrt P+1$).

For the last two bounds, after conditioning on the desired message, the remaining output is $V=g\sum X_\ell^n+Z^n$ up to translation, with one or two interferers. Its entropy above noise per use is at least $I(S;V)/n$ for $S=\sum A_\ell$. The integer error $S-\operatorname{round}(V/g)$ has rms at most $2+2+1/2$. Its entropy per coordinate is below 5 bits by adding independent uniform $[-1/2,1/2]$ dithers and using Gaussian maximal entropy. This proves the bounds. The same argument retaining just $i,j$ at receiver $i$ gives $R_i\le L-H_n(A_j)+8$, hence $\mathcal C\subseteq D(L+16)$.

At a common achievable rate $R$, put $E=L-2R+16$. Then $H_n(A_i+A_j)-H_n(A_\ell)\le E$ for $\ell=i,j$. Wu–Shamai–Verdú, Appendix E, Theorem 14, applied in $\mathbb Z^n$, gives
$$
H_n(qA_i+pA_j)-H_n(A_i+A_j)
\le \tau[2H_n(A_i+A_j)-H_n(A_i)-H_n(A_j)],
\quad \tau=7\lfloor\log p\rfloor+7\lfloor\log q\rfloor+2.
$$
Consequently $R\le(1+2\tau)E+8$ in the limit, so $L\le(3+4\tau)E$. Since $\tau\le14\log(2q)$, the common capacity $R_*$ satisfies
$$
L/2-R_*\ge L/(118\log(2q))-8. \tag{1}
$$
Taking $P=\min(T,|g_i-p/q|^{-2})$ gives the lower bound of Claim 2, including exact rationals. The argument uses only one near-rational row.

**Claim 1.** Use $g_i=g$ and let $F(g,P)$ be the supremum of $\min_i r_i$ over the proposed region. Covering the common capacity point gives $F\ge R_*-c$, and downward closure of capacity gives $F\le R_*$ even for a proposed region lacking that closure. Test $F>L/2-c-7$. At every $g=m/q\in[1/2,1]$ with $q=\lfloor P^{1/(500(c+20))}\rfloor$, (1) makes this false for all sufficiently large $P$, since $\log(2q)\le2\log P/(500(c+20))$.

Between each two consecutive such points choose $g=u/M$ with $M$ the largest power of two at most $P^{1/4}$ and $u$ odd. This is possible since $2/M<1/q$. Use independent uniform digits $0,\ldots,Q-1$ with $Q=M/2$, scaled by $\sqrt P/Q$. At a receiver, the desired digit $a$ and the sum $b$ of the other digits give distinct integers $Ma+ub$ by reduction modulo $M$, since $0\le b<M$. Received separation is at least $\sqrt P/(QM)\ge1$.

In general, with separation $\delta\le1$, ordering the noiseless points and taking the nearest to the noisy observation gives a rank error of magnitude at most $2|Z|/\delta$. Its entropy is at most $\log(10/\delta)$ by the same dither bound. Thus the conditional entropy of the desired digit given the output is at most this much. Independent i.i.d. random codebooks with each receiver decoding its own digit sequence achieve the resulting mutual informations simultaneously (averaging over other codebooks gives the memoryless marginal channel, then union bound over receivers). Here $R_*\ge\log Q-\log 10>L/2-6$, so the test is true. This proves the component count. The test is an existential real quantifier over rates exceeding the threshold. Cylindrical cell decomposition bounds the number of components of its one-dimensional fibers uniformly in $P$ and the threshold for any fixed definable description, a contradiction.

**Claim 2, achievability.** Fix $B=B_T$, $d=\lceil B\rceil+2$, $Q=\lfloor P^{1/(4d)}\rfloor$. If $Q<2K$, zero rate already loses at most $d\log(2K)$ from $L/2$. Otherwise each user sends
$$
X=\frac{\sqrt P}{dQ}\,\theta\cdot U,\qquad U\text{ uniform on }\{0,\ldots,Q-1\}^d,
$$
with independent users and common $\theta\in[0,1]^d$. This meets even peak power. Received differences before scaling are $\theta\cdot v$, $v=a+g_i b$, for integer vectors $\|a\|_\infty\le Q$, $\|b\|_\infty\le KQ$, $(a,b)\ne(0,0)$, representing differences of desired vectors and aggregate interference vectors.

Put $m=\|v\|_\infty$. Then $m\ge(2KQ)^{-B}$. Indeed, a nonzero coordinate of $b$ gives a rational with denominator $q\le KQ$ by dividing the corresponding $-a$ coordinate by it. The nearest numerator to $qg_i$ can be chosen in $[1,q]$. The truncation in $B$ cannot intervene since $(2KQ)^B\le Q^{2B}<Q^{2d}\le\sqrt T$. If $b=0$, $m\ge1$ directly.

For each row, counting pairs with multiplicities gives
$$
\sum_{a,b}' m^{-1}\le(200K^2)^d Q^{2d-1}.
$$
For $m<1$ there are at most $(9KQ)^d$ pairs by fixing $b$ first, each contributing at most $(2KQ)^B$. For $m\ge1$ use shells $2^{l-1}<m\le2^l$, $0\le l\le\lceil\log((K+1)Q)\rceil$. There are at most $(9KQ\,2^l)^d$ pairs per shell. Summing gives at most $4(9KQ)^d(4KQ)^{d-1}$ since $d\ge2$. These bounds give the display.

For uniform independent coordinates of $\theta$, conditioning on all but a coordinate of maximal $|v_j|$ bounds $\Pr(|\theta\cdot v|<t)$ by $2t/m$. With
$$
\delta=(400K^2)^{-d}/(4Kd),\qquad t=\delta dQ/\sqrt P,
$$
the union probability over all rows and pairs is at most $2Kt(200K^2)^dQ^{2d-1}<1$. Fix a successful projection. Distinct desired and aggregate vector pairs are separated by $\delta$ after scaling. The rank argument now gives
$$
R_*\ge d\log Q-\log(10/\delta)\ge L/2-20d\log(2K).
$$
For $s=(L-40d\log(2K))_+$ the equal point $s/2$ and all single-user points $s e_i$ are achievable. Their downward closed convex hull is $D(s)$. Indeed, if the largest coordinate $x>s/2$, mix its axis point with the equal point to obtain $x$ there and $s-x$ elsewhere. This proves Claim 2. Clipping each coordinate by subtracting $4b$ down to zero takes $D(L+2b)$ into $D((L-2b)_+)$, giving the requested additive form on the stated subclass. For $P<1$ use the zero region and the single-user bound.

## Verification

The problem is open with `lean_status: pending`. There is no paired frozen statement, so I checked the written inclusions only. No earlier attempt directory existed. I checked the truncation at exact rationals, the small-$Q$ case, simultaneous separation across receivers, and the use of a third receiver distinct from the rational row. No numerical estimates are needed.

Bounded $\sup_T B_T$ is equivalent to a polynomial lower bound on every rational approximation error, exactly the stated finite-exponent condition for irrationals. Almost every gain satisfies it since the lengths of the intervals of radius $q^{-3}$ around the $q$ candidates sum over $q$ to a finite number, and finitely many exceptions can be absorbed by increasing the exponent. This contradicts the unbounded-partial-quotient criterion proposed in `hypotheses/real-interference-alignment-diophantine-snr-threshold.md`, whose review already challenged it via nested constellations. Here the criterion follows for all powers and arbitrary codes.

For an explicit counterexample take all $g_i=[0;1,2,3,\ldots]$. For denominator $q$, take the first convergent $p_n/q_n$ with $q_n\ge2q$. The recurrence $q_n=nq_{n-1}+q_{n-2}$ gives $n\le 2q+1$ and $q_n=O(q^2)$. Since the reduced convergent differs from $p/q$ and has error below $1/q_n^2$, the error of $p/q$ is at least $1/(qq_n)-1/q_n^2\ge1/(2qq_n)$. Thus unbounded partial quotients coexist with a bounded gap.

## Dead ends

Pairwise bounds alone miss (1). A single arithmetic progression also loses separation near good rational approximants. The projection proof uses the fact that interference collapses to one vector sum per receiver. With unrelated cross-gains the differences can involve $K$ separate digit vectors and the count no longer gives constant spacing. The bound on $G_T$ concerns the worst power up to $T$ and can overestimate the deficit at individual powers. Claim 1 leaves open algorithms with integer searches or other growing formula complexity and unrestricted elementary expressions such as sine on unbounded arguments. General efficiently computable regions and exact symmetric capacity remain open here.

## References

- No prior attempt for this problem. For the definability method see `attempts/quantum-capacity-single-letter/2026-12-03-codex-attack-quantum-horizon.md` and `attempts/fsc-feedback-capacity-non-unifilar/2026-12-12-codex-new-r1-c.md`. Checked [Wilkie, §5 and Theorem 5.2](https://smf.emath.fr/system/files/2017-08/smf_ast_326_131-142.pdf) for cell decomposition and the real exponential field.
- Checked [Wu, Shamai and Verdú, Appendix E, (289)–(290), and (245)–(247)](https://citeseerx.ist.psu.edu/document?doi=74f633883d587d4db06a4339b69e945de406ce94&repid=rep1&type=pdf) for the entropy inequality and logarithmic DoF deficit example. The finite-power rounding and gain perturbation above keep the additive loss independent of the denominator.
- Checked [Ordentlich, Erez and Nazer, Theorem 1](https://arxiv.org/pdf/1206.0197) for the outage qualification missing from the problem summary, and [Chaaban and Sezgin, discussion around (98)](https://repository.kaust.edu.sa/bitstreams/49ab9157-a48b-4865-8d3c-f5f56a45090f/download) for the strong-interference gap dependence.
- Checked [Gül et al., Theorem 1 and §IV](https://shamai.net.technion.ac.il/files/2022/04/IT-68-3-2022-gsjbs.pdf) on injectivity for DoF and [Estela and Valencia-Cordero (2024), abstract](https://pubmed.ncbi.nlm.nih.gov/39056937/) on constrained weak-interference lattice coding. Searched also for 2025–26 symmetric Gaussian K-user constant gaps, Liouville gains, random directions, rational DoF bounds and o-minimal capacity formulas. I did not find the finite-horizon criterion or component lower bound in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
