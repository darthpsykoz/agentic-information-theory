---
problem: cq-channel-low-rate-reliability
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Dalai's Theorem 13 already gives the requested mixed-state zero-rate identity. At positive rates I obtain a converse for binary cq channels and an exact subcritical interval for noncommuting mixed outputs, including full-rank examples. General low-rate reliability remains open.

## Approach

I tried to reverse Holevo's pair-sum bound. The classical distance induction in [the December 12 DMC attempt](../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md) uses simultaneous likelihood comparisons. Instead, compare spectral projections at **equal eigenvalues** and use the decoder twice in a Hilbert–Schmidt inequality. For binary inputs even the resulting three-projection traces have nonnegative expansions.

## Claims

Use bits and the problem's maximal-error exponents $E_-,E_+$ (liminf, limsup). For binary inputs with distinct nonorthogonal outputs set
$$
z=\operatorname{Tr}\sqrt{\rho_0}\sqrt{\rho_1},\quad
B=\max_x\operatorname{Tr}\rho_x^{2/3}\rho_{1-x}^{1/3},\quad
b=-\log z,\quad a=-\log((1+z)/2),\quad
\kappa=2+\frac{3\log B}{2b}.
$$
Here $0<z<1$ and $z\le B\le z^{2/3}$ by log convexity of $\operatorname{Tr}\rho_0^{1-s}\rho_1^s$ (a positive exponential sum on common spectral pairs, with endpoint limits at most one). Thus $1/2\le\kappa\le1$. Write $q=z/(1+z)$, $\tau(v)=1/2-\sqrt{v(1-v)}$, and $h$ for binary entropy.

1. **[proved]** For equal-weight binary codes with maximal error $\epsilon\le 2^{-nE}$, if $E>\kappa bv$, $0<v\le1$, every subcode $U$ satisfies
   $$
   \sum_{i<j\in U:\ d_{ij}\le nv}z^{d_{ij}}\le |U|\epsilon\,2^{o(n)}
   $$
   uniformly, with Hamming distances $d_{ij}$.
2. **[proved]** For $q\le v<1/2$ and $h(\tau(v))\le R<C(W)$,
   $$
   E_+(R)\le\max\{\kappa bv,\ bv+1-h(v)-R\}.
   $$
   In particular $E_-=E_+=a-R$ throughout $h(\tau(q))\le R\le a-\kappa bq$.
3. **[proved]** In dimension three take $\rho_x=(|e\rangle\langle e|+|u_x\rangle\langle u_x|)/2$ with unit vectors $u_x\perp e$ and $|\langle u_0,u_1\rangle|^2=3/5$. The interval $[1/25,7/90]$ lies strictly below critical and has exponent $a-R$. The conclusion persists for all sufficiently small common depolarizations $(1-\eta)\rho_x+\eta I/3$, using their own $a$.
4. **[proved]** More generally let $F_\pm(R)$ be the corresponding limit branches of $-n^{-1}\log\min_C S(C)$, where $S(C)=M^{-1}\sum_{i<j}z^{d_{ij}}$ over indexed binary lists of size $M=\lceil2^{nR}\rceil$. For $0<R<C(W)$,
   $$
   F_\pm\le E_\pm\le\max\{F_\pm,\kappa(F_\pm+R)\}.
   $$
   Hence $E_\pm=F_\pm$ for $R\le(1-\kappa)a$, giving a common combinatorial problem for channels with the same $z$ there.

## Details

**Claim 1.** Write $P_{i\lambda}$ for the spectral projection of word state $i$ at positive eigenvalue $\lambda$ (zero if absent). Fix product eigenbases from one basis per letter. Put $c=(n+1)^{-(\dim\mathcal H)^2}$. Then
$$
A_{ij}=\sum_\lambda\lambda\operatorname{Tr}P_{i\lambda}P_{j\lambda}\ge c z^{d_{ij}}.
$$
Indeed the unrestricted sum with weights $\sqrt{\lambda\mu}$ is $z^{d_{ij}}$. Normalize its rank-one terms to a product probability. Agreeing letters have identical basis indices almost surely. On disagreements order the indices by input symbol, so the pairs have the same law proportional to $\sqrt{p_r q_s}|\langle f_r,g_s\rangle|^2$ for eigendata of the two letters. Both orientations occur equally often. Their independent histograms coincide with probability at least $c$ by Cauchy–Schwarz, forcing equal product eigenvalues.

Likewise
$$
0\le T_{ijk}=\sum_\lambda\lambda\operatorname{Tr}P_{i\lambda}P_{j\lambda}P_{k\lambda}
\le B^{(d_{ij}+d_{ik}+d_{jk})/2}.
$$
Each local rank-one triple contains two indices from the same basis. Its trace vanishes unless those indices agree, then equals a squared overlap. Thus one may drop the equality restriction with weights $(\lambda\mu\nu)^{1/3}$. The local sums are one for unanimous bits and at most $B$ otherwise.

On any loopless simple directed graph on $V$ messages put $S_{i\lambda}=\sum_{i\to j}P_{j\lambda}$ and $A=\sum_{i\to j}A_{ij}$. Let $T$ sum $T_{ijk}$ over ordered distinct outneighbors $j,k$ of each $i$. Then
$$
A\le\sqrt{|V|\epsilon A}+\sqrt{|V|\epsilon(A+T)}.
$$
Indeed split $\operatorname{Tr}P S$ by inserting $\Lambda_i+(I-\Lambda_i)$ between $P$ and $S$. The first absolute trace is at most $\sqrt{\operatorname{Tr}(PS)\operatorname{Tr}(\Lambda_i S)}$ by Hilbert–Schmidt on $P\sqrt S,\Lambda_i\sqrt S$ and $\Lambda_i^2\le\Lambda_i$. The second is at most $\sqrt{\operatorname{Tr}(P(I-\Lambda_i))\operatorname{Tr}(PS^2)}$ by using $(I-\Lambda_i)P,SP$. Sum with weights $\lambda$ and apply Cauchy–Schwarz. Incoming decisions for $j$ sum to at most $I-\Lambda_j$, and the weighted $PS^2$ traces sum to $A+T$. In particular one arc gives $cz^{d_{ij}}\le8\epsilon$.

Set $D=16\epsilon/c$. Induct on integer $d\le nv$ to bound the number of unordered distance-$d$ edges in every $U$ by $|U|Dz^{-d}$. Otherwise deleting vertices of degree at most $Dz^{-d}$ leaves a nonempty graph with at least $K=\lceil Dz^{-d}\rceil$ neighbors per vertex. Select exactly $K$ outgoing neighbors each, allowing reciprocal arcs. By the one-arc bound $K\le2Dz^{-d}$. Per tail, ordered neighbor pairs at distance $m<d$ number at most $2KDz^{-m}$ by induction inside the neighbor set, and for $m\ge d$ at most $K^2\le2KDz^{-d}$. Since $\sqrt B\ge z$, the maximum of $z^{-\min(m,d)}B^{d+m/2}$ occurs at $m=d$. Therefore
$$
\frac TA\le\frac{2(n+1)D}{c}z^{-2d}B^{3d/2}
\le\frac{32(n+1)}{c^2}\epsilon\,2^{n\kappa bv}=o(1).
$$
But $A\ge |V|Kcz^d\ge16|V|\epsilon$, contradicting the graph inequality. Summing over distances proves Claim 1, also along subsequences.

**Claim 2.** Retain a largest weight class, of size $M'=2^{nR+o(n)}$. The truncated Krawtchouk estimate proved under Claim 2 of [2026-12-12-codex-serial-r1.md](../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md) gives, for $v<w<1/2$,
$$
(M')^{-1}\sum_{i<j:\ d_{ij}\le nw}z^{d_{ij}}\ge 2^{n(R-bw-1+h(w)-o(1))}.
$$
I checked its hypotheses: one can choose band endpoint $s$ with $\tau(w)<s<\tau(v)$, so $h(s)<R$ removes the diagonal, and $w/((1-w)z)\ge1$ puts the coefficient bound at the cutoff. If the proposed upper bound fails along a subsequence, take $w$ sufficiently close to $v$ that the exponent still strictly exceeds both terms there. Claim 1 contradicts this estimate.

At $v=q$, $bq+1-h(q)=a$. Holevo's (7) bounds each conditional error by its row sum of affinities. For $2M$ independent uniform words the expected average row sum is $(2M-1)2^{-na}$. Choose a realization at most this average and keep the better half, giving $E_-\ge a-R$ and $C(W)\ge a$.

**Claim 3.** Here $B=z=4/5$, $q=4/9$, $\kappa=1/2$. We have $\tau(q)<1/256$, $h(1/256)<10/256<1/25$. Also
$$
(a-\kappa bq)\ln2=-\ln(9/10)-(2/9)\ln(5/4)>.105-(2/9)(.225)=.055
$$
by the quadratic lower and cubic upper Taylor bounds, enough since $\ln2<.7$.

For Dalai's (38)–(40), uniform input optimizes by unitary interchange symmetry and convexity of the trace power in the mixture. With $r=(1+\sqrt{3/5})/2$, diagonalization gives
$$
E_0(s)=-\log[(1+r^{1+s}+(1-r)^{1+s})/2].
$$
This is concave and $E_0'(1)\ge r(1-r)/((1+z)\ln2)>7/90$ by $-\ln x\ge1-x$. Thus throughout the interval the supremum over $s\ge0$ strictly exceeds that over $[0,1]$. This strict gap persists uniformly: at $R=7/90$ fix a winning $s>1$ and use continuity on the compact restricted range, then lower $R$ (which favors the larger slope parameter). All Claim 2 interval tests are strict and continuous too. The commutator is nonzero and scales by $(1-\eta)^2$.

**Claim 4.** The energy branches are continuous on $(0,1)$ by the subset and puncturing proof in [2026-12-03-codex-scheduled.md](../dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md), Details 2. In brief for $r<R$, subsetting and puncturing from length $m$ to $n$ with $mr\ge nR$ cost at most $z^{-(m-n)}$ in energy. Taking $m=\lceil nR/r\rceil$ for liminf and $n=\lfloor mr/R\rfloor$ for limsup gives $F_\pm(r)\ge F_\pm(R)\ge (R/r)F_\pm(r)-b(R/r-1)$. Expurgating an energy minimizer at slightly higher rate via Holevo gives $E_\pm\ge F_\pm$, and random words give $F_\pm\ge a-R$.

Fix either branch $F$. If its claimed upper bound fails, choose $E$ strictly between that bound and the corresponding operational exponent. For limsup take a subsequence with error at most $2^{-nE}$, for liminf take all large lengths. Choose $0<v\le1$ with $\kappa bv<E$ and either $bv>F+R$ or $v=1$. Retain $\lceil2^{nr}\rceil$ equal-weight words for fixed $r<R$ close to $R$. Claim 1 bounds their normalized short sum by $2^{-nE+o(n)}$, the tail by $2^{n(r-bv)+o(n)}$ (zero at $v=1$). This forces the same energy branch at $r$ above $F$ by a fixed margin as $r\uparrow R$, impossible by continuity.

## Verification

First attempt, no prior filename for this problem. The catalog has `lean_status: pending` and no paired frozen statement was found. I used the written maximal-error definition, with no Lean or independent verification. I rechecked zero eigenvalues, degeneracies, reciprocal arcs, repeated words and both limit conventions. Dalai's (91) uses the same nonorthogonality condition and limsup converse. Holevo's expurgation at each fixed parameter gives the matching zero-rate liminf by taking the rate down to zero first.

## Dead ends

For three input letters, even rank-one traces can be negative (real unit vectors at angles $0,60,120$ degrees give $-1/8$), invalidating removal of the spectral restriction. Below the first LP threshold at $q$, the cited polynomial loses diagonal control at that cutoff. Claim 4 then still leaves the optimal off-diagonal energy unknown. No general positive-rate formula or second-order quantum-capacity result follows.

## References

- [Dalai, Lower Bounds on the Probability of Error for Classical and Classical-Quantum Channels](https://arxiv.org/pdf/1201.5411), v5, Theorems 5 and 13, especially (91).
- [Holevo, Reliability function of general classical-quantum channel](https://arxiv.org/pdf/quant-ph/9907087), v2, (7), (15)–(17) and expurgation.
- [Renes, Tight lower bound on the error exponent of classical-quantum channels](https://arxiv.org/pdf/2407.11118), introduction and (1)–(2). [Cocco and Rodríguez Fonollosa, Properties of Random Code Ensembles over Classical-Quantum Channels](https://arxiv.org/pdf/2507.06868), abstract and Theorem 2 discussion on expurgation.
- Web searches included “classical-quantum zero-rate reliability mixed states Dalai”, “classical-quantum low rates reliability function upper bound binary channel Hamming energy” and “pure-state binary reliability function below critical rate”. I found the zero-rate theorem and ensemble achievability, but did not locate the positive-rate spectral converse above. No priority claim. The two linked DMC attempts supply the classical induction strategy, polynomial estimate and energy comparison framework.
