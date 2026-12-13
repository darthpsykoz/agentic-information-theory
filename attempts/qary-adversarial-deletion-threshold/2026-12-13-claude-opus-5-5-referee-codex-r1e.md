---
problem: qary-adversarial-deletion-threshold
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context referee report on `2026-12-12-codex-new-r1-e.md`. I checked its binary Claim 1 line by line against the baseline `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md`, and I checked the projection in its Claim 2. I found no mathematical error. The argument is very compressed, and several steps are stated as one-liners whose full proofs take a paragraph each. I wrote those out below; none needed a new idea. The constant is $r=(13-4\sqrt5)/178\approx0.0227850$. The consequences are $\delta_0(2)\le(165+4\sqrt5)/356\approx0.488608$, $\delta_0(3)\le0.659072$ and $\delta_0(4)\le(521+4\sqrt5)/712\approx0.744304$. All of this is unrefereed beyond this single pass, and nothing is Lean-checked.

**Verdicts.** Claim 1 is CONFIRMED, at single-referee level, with expository repairs recommended and no mathematical repairs. Claim 2 is CONFIRMED. The binary corollary $\delta_0(2)\le(1-r)/2$ follows directly.

## Approach

I read the target and the baseline side by side. I re-derived each changed step: multi-threshold regularity over all subintervals, the density potential, the class records, the linear target $1+r+ax$, the direct matching, the marks, the two-ended traversal and the closing algebra. I then checked the constants in exact rational arithmetic. A script builds the two-ended common subsequence explicitly on random blocks. The primary sources for the projection and the comparison bounds were re-read.

## Claims

1. **[proved]** (Referee check of r1-e Claim 1.) The proof of r1-e Claim 1 is correct as written, modulo the expository expansions in Details §1–§6. For each $\epsilon>0$ there is $A$ such that every family of more than $2^{(\log_2n)^A}$ binary words of length $n\ge n_0(\epsilon)$ contains two distinct words with $\mathrm{LCS}\ge((1+r)/2-\epsilon)n$, where
   $$r=\frac{z_*^2}{1+2z_*^2}=\frac{13-4\sqrt5}{178}=0.02278498\ldots,\qquad z_*=\frac{\sqrt5-1}{8}.$$
2. **[proved]** (Corollaries.) Given Claim 1: $\delta_0(2)\le(1-r)/2=(165+4\sqrt5)/356=0.4886075\ldots$, and $\delta_0(q)\le1-(1+r)/q$ for every $q\ge2$. This gives $0.6590717$ for $q=3$ and $(521+4\sqrt5)/712=0.7443038$ for $q=4$. The binary gap below $1/2$ is $r/2=0.011392$. That is $8.566$ times the $0.00133$ of the baseline and of the paper `paper/adversarial-deletion-threshold/`.
3. **[proved]** (Scope.) The two-ended trick is specific to **pairs**. It does not improve the paper's fixed-list constants $r_j$ for $j\ge3$ (list size $\ge2$). Those remain as in the baseline.
4. **[heuristic]** (Optimality of $D=1/4$ inside the argument.) At the design point $x=0$, letting the cutoff $D$ vary raises $r$ only to about $0.022797$, near $D\approx0.2443$. The side conditions were not rechecked there. The clean choice $D=1/4$ loses less than $0.06\%$ of the gap.

## Details

Notation is as in r1-e. Words are majority-1 after complementing. They have $M\ge n/2$ units $10^{g_i}$, and the gaps are padded to $N<2M$.

### 1. Regularity (1): checked

- **Labels.** There are $l$ thresholds and $2l$ progressions $a2^i$ with $a\le2l$. Each label takes values in $\{0,\dots,\log_2N\}\cup\{\infty\}$, so $H(X)\le2l^2\log_2(\log_2N+2)=O_l(\log\log n)$. ✔.
- **Served-demand identity.** After greedy exhaustion within nested cells, a cell of width $w$ has exactly $(cw-Z)_+$ unmet demand. Matches inside smaller cells are internal and use equal amounts of supply and demand. The phase is uniform modulo $w$ because $w$ divides the top width. Each window $[x,x+w)\subseteq U$ is therefore a cell with probability $1/w$, so the expected full-cell sum is exactly $F_{c,w}(U)$. Two partial cells add at most $2cw$. ✔.
- **Pinsker step.** $H(X\mid D_d)-H(X\mid D_{d+l})=\mathbb E_I\big[\tfrac1K\sum_{\rm children}D(P_{\rm child}\|P_I)\big]$, and Pinsker gives at least $2\eta^2/K$ per TV-bad block. ✔.
- **Density potential.** The width-weighted mean of $\sqrt{\rho}$ starts at most 1, because the global density is at most $(n-M)/N\le1$. It is non-increasing under refinement by concavity. Strict concavity and compactness of $\{\rho\in[0,2K]^K:\ \bar\rho\le2,\ \max|\rho_i-\bar\rho|\ge\eta\}$ give a positive gap $\gamma(l,\eta)$ for each density-bad block. ✔.

  This potential is a genuinely new ingredient compared with the baseline. The baseline only needed the middle-interval inequality (2) there. Here the first part of (1) is needed for every subinterval.
- **Depth.** The number of non-good steps is $O_l(\log\log n)$. Hence $B\ge N/(\log n)^{O_l(1)}\to\infty$, and $B\le N2^{-l}=o(M)$ because the starting depth is $l$. ✔.
- **Subintervals.** Unions of children are mixtures of child laws, so they are within $\eta$ of the parent in TV. Moving an endpoint by one child costs at most $cB/K$. Rounding the width to a progression width costs $c(h-w)+2(h-w)Z(U)/h\le ch/l+4B/l$, using $Z(U)\le2B$. Every error term is $O(c\eta B+cB/K+B/l+ch)=o(B)$, uniformly in $J\subseteq I$ and $h=o(B)$, for each fixed $c$. ✔.

  I verified the Lipschitz estimate with general $c$ (the baseline had only $c=1$) exhaustively on small arrays (script Part C).

### 2. Records and the class count: checked

Each class records the following: majority bit, $M$, leading zeros, depth, bad flags, all block totals $Z(I)$, $v$, and $F_{c,v}(I)$ for the stage thresholds. These are poly($n$) options per block over $(\log n)^{O_l(1)}$ blocks. That gives $2^{(\log n)^{O_l(1)}}$ classes. ✔.

Common block totals are essential for two things. They make the per-block baseline $\max(1,\rho)B$ available to both words. They also make the target $1+r+ax_I$ common to the class. Common $F_{1+b,v}(I)$ makes $H_b$ common to every word of the class. ✔.

### 3. Linear target and summation: checked

- **Summation.** Summing $(1+r+ax_I)B$ over blocks gives $(1+r)M+a(Z_{\rm tot}-M)$. With leading zeros matched exactly, this is at least $(1+r)M+a(n-2M)$. The difference from $(1+r)n/2$ is $(M-n/2)(1+r-2a)\ge0$, since $a<0.126$. ✔.
- **Bad, partial and dense blocks.** On bad and partial blocks, and on blocks with $\rho>2$, $\max(1,\rho)B\ge(1+r+ax)B-rB$. So the loss is at most $r$ times $o(M)$. The paper states $(1+r)$; that is looser but harmless. ✔.
- **Equal draws.** Equal draws have probability at most $1/l$. ✔.
- **Failure range.** On failure, $y>0$ and $x<y$. This gives $-r/a<x<r/(1-a)$ and $0<y<0.02607$. Here $r/a=0.18099<1/4$, which yields $x>-D$ with margin. The fixed failure margin $\epsilon'$ keeps $x\ge-D+\epsilon'/a$, so the strict inequalities survive the limit. ✔.
- **Inequality (2).** We have $f(y)=z+4z^2$ with $z^2=y/(1-2y)$ and $dy/dz=2z/(1+2z^2)^2$. Hence $f'(y)=(1+8z)(1+2z^2)^2/(2z)$. Its logarithmic $z$-derivative has the sign of $-1+6z^2+64z^3$, which is negative for $z<0.2286$. On the failure range $z<0.18$, so $f$ is concave. The tangent at $r$ dominates, and $f(r)=z_*+4z_*^2=1/4$ exactly. ✔ (script Part A, exact plus a grid check).

### 4. Per-block lemma: checked

- **$v=o(B)$.** For widths $h\ge\epsilon B$, windows have density $\rho+o(1)$, so $F_{1,h}(I)\le(-x)_++o(1)/\epsilon$ in units of $B$. This is below $D$. ✔.
- **$v=0$.** We have $F_{1,1}(I)=\#\{g_i=0\}<DB$. Appending a zero at jointly nonempty gaps gains $\sum_iP(g_i>0)^2\ge(1-D)^2B$. ✔.
- **$H_b$ identity.** It follows from $t_+=t+(-t)_+$ applied to $Z-(1+b)v$, together with $((Z-v)_+-bv)_+=(Z-(1+b)v)_+$. Boundary cells carry $o(B)$ zeros. $H_b$ is 1-Lipschitz and non-increasing in $b$. Also $P=H_0\ge x+D$. ✔.
- **Direct matching.** In each cell, the better of "ones" and "zeros" gains at least $\min(e_1,e_2)\ge\min(s_1,s_2)$, with $s=\min(e,kv)$. Integrate over levels using independence, with a common phase. The total level measure is at most $kB$. Cauchy–Schwarz then gives gain $\ge(P-H_k)^2/k$, so failure forces $H_k\ge P-\sqrt{ky}$. ✔.
- **Marks.** $\mathbb E\sum vp=\mathbb E\sum[(e-kv)_+-(e-(k+b)v)_+]/b=VB$. The marked excess lies in $[S-b,S]B$ because $0\le(e-kv)_+(1-p)\le bv$ cellwise. Using $m$ pieces with independent phases and marks, bounded per-piece contributions (zeros $\le\rho B/m+o(B)$) and Chebyshev, the quantities concentrate for both words simultaneously. ✔.
- **Two-ended traversal.** This is the new idea. The leader prefix uses $uB$ units. The follower uses at most $\tau B+(u-uV)B+\sum(v+e)=(\tau+u+uS)B+o(B)$ units. Each word plays leader on one side and follower on the other. Each word therefore uses $(2u+uS+\tau)B+o(B)=(1-\tau)B+o(B)<B$ units, and the traversals cannot cross. ✔.

  Reversing the right-hand traversal is harmless: matching only counts symbols inside sets of units. The left pairs and the reversed right pairs are increasing in both coordinates, and their concatenation is a common subsequence. Script Part D checks this explicitly on random blocks, including actual index monotonicity and symbol equality.
- **Shortfall.** The consumption before each reservation does not depend on realized shortfalls, because the whole reservation is consumed. So the start is $s+c_0$, with $s$ uniform on $\{0,\dots,\lfloor\tau B\rfloor\}$ and $c_0$ deterministic given the marks. The expected shortfall equals $hF_{1,h}(J)/(\lfloor\tau B\rfloor+1)$ exactly (script Part D, 300 exact cases). Since $h=v+e>v$, maximality gives $F_{1,h}(I)<DB$ for the follower. Here $h=o(B)$ uniformly, because cells of width $v=o(B)$ carry $o(B)$ zeros.

  By (1), $F_{1,h}(J)\le D(\tau B+h)+o(B)$. Dividing by $\tau B$ with $\tau$ fixed gives $(D+o(1))h$. The $o(1)$ is uniform over cells, so it survives summation, since $\sum h=O(B)$. ✔.

  **This is the essential point.** The baseline needed shifts of order $tB$ and a middle interval because its follower drifts globally. Here the skip window $\tau B$ can be an arbitrarily small fixed fraction of $B$. Uniform subinterval regularity still transfers the block-average deficit bound to the window. The only price is the order of limits: $\tau$ is fixed before $l\to\infty$.
- **Length.** Each side has output at least $u[1+(1-D)(S-b)-DV]B-o(B)$. With $u\to1/(2+S)$, the gain is $[(1/2-D)S-DV]/(1+S/2)$. ✔.
- **Closing algebra.** With $D=1/4$, take $k_0=D/(1/2-D-y/2)=1/(1-2y)$. The $V$ coefficient vanishes, and
  $$(1/2-D-y/2)\cdot\frac{4y}{1-2y}=y$$
  holds identically (exact check). We have $H_{k_0}\ge P-\sqrt{k_0y}\ge D+x-z(y)\ge f(y)-z(y)=4y/(1-2y)$. The limits $k\downarrow k_0$ and $b\downarrow0$ are legitimate, because $0\le V\le1$ and $H$ is Lipschitz. ✔.

### 5. Claim 2 (projection): checked

GHL v2, §1.1, derives Theorem 1.2 exactly this way. They pigeonhole the top pair into a fraction of at least $1/q^2$ of the code, then restrict to a length-$2N/q$ $\{i,j\}$-subsequence and apply Theorem 1.1. In r1-e, the two most frequent letters occur at least $2n/q$ times, so truncation to $\lceil2n/q\rceil$ is possible. A collision gives $\mathrm{LCS}\ge2n/q$. Otherwise Claim 1 at length $n'=\lceil2n/q\rceil$ gives $\mathrm{LCS}\ge(1+r-2\epsilon)n/q$. That exceeds $n-\lfloor\delta n\rfloor$ for large $n$ whenever $\delta>1-(1+r-2\epsilon)/q$. Projection does not increase LCS. ✔.

For $q=2$ no projection is needed. Since $\mathrm{LCS}>(1-\delta)n$ with linear slack implies $\mathrm{LCS}\ge n-\lfloor\delta n\rfloor$, quasipolynomial size gives rate 0 for every $\delta>(1-r)/2$. ✔.

### 6. Expository repairs recommended (no mathematical change)

1. State (1) quantitatively: for each $\epsilon$ and fixed $c$ there is $l_0$ such that, at stages $l\ge l_0$, the error is at most $\epsilon B$ for all $J\subseteq I$ and all $h\le\epsilon_l B$. Then make the order of limits explicit: $\tau,b,k,m$ fixed, then $l\to\infty$, then $m\to\infty$, $\tau\to0$, $b\to0$, $k\downarrow k_0$.
2. Spell out the identities used tacitly in §3–4 above: the $H_b$ identity, the bound $(e-kv)_+(1-p)\le bv$, and the exact expected-shortfall formula.
3. The bad-block loss is $r$ per unit width, not $1+r$.
4. Say explicitly that $u$ is computed from class-common finite-$n$ analogues of $H_k,H_{k+b}$, so the scheme is defined before the limit.
5. Note that the argument is for $j=2$ only.

### 7. What the paper would need to change

Folding this into `paper/adversarial-deletion-threshold/` is justified: an $8.6\times$ larger gap, and a shorter argument for $j=2$. Required changes:

- **Main theorem.** Replace $r_2=133/50000$ and $0.49867$ by $r=(13-4\sqrt5)/178$ and $\delta^*\le0.48861$ (outward-rounded: $(1-r)/2<0.488608$).
- **Unique decoding.** Add the multi-threshold, all-subinterval regularity, including the $\sqrt\rho$ potential. Add the linear target $1+r+ax$ and the two-ended traversal as a separate section. Keep the leader-rotating clock for $j\ge3$.
- **Rewrite or delete Proposition 3 and the Remark after it.** Proposition 3 ("intrinsic ceiling of single-scale shifted alignment") is about the baseline parametrisation $(m,D,t)$. It is not contradicted, since the new gain $rn/2\approx0.0114n$ is below its $0.02145n$. But the Remark that $0.49867$ is "optimal to five decimal places" and the "requires going beyond single-scale shifted alignment" open-problem text become misleading.
- **$q$-ary theorem.** At $L=1$ it becomes $1-(1+r)/q$, giving $0.744304$ at $q=4$. Update the abstract, Table I and README.
- **Lean gate.** The paper's Lean gate (§1.6) remains unmet. The new material adds Lean obligations; it does not remove any.

### Novelty

I re-read GHL v2 §1.1. Theorem 1.1 there gives $\delta_0\ge10^{-40}$ in the introduction and $1/900\cdot10^{-36}$-type constants in Theorem 8.5, and Theorem 1.2 is the projection. For BGH v2 I read only the abstract page (stated results $\sqrt2-1$ and $1-2/(k+\sqrt k)$); I did not re-read its constructions. A web search for 2025–2026 improvements of the zero-rate upper bound found nothing beyond GHL. Within the repository the only comparison is the unverified baseline ($0.49867$) and the 12-11 attempt ($1/2-2^{-22}$). I know of no published binary constant of this size. The ingredient that appears new is the two-ended, both-words-lead matching with uniform subinterval regularity. This is a search, not an exhaustive priority claim.

## Verification

Script: [`code/referee_r1e_check.py`](code/referee_r1e_check.py). Run with `python3 -B attempts/qary-adversarial-deletion-threshold/code/referee_r1e_check.py` (about 45 s). The four parts and their results are:

- **Part A.** This uses exact rationals with $\sqrt5\in[2.236067977,2.236067978]$.
  - $r=(13-4\sqrt5)/178$ agrees with $z_*^2/(1+2z_*^2)$ on that bracket.
  - Scalar bounds: $a\in[0.125888,0.125888]$, $r/a<0.181$, $y_{\max}<0.02607$, $z(y_{\max})<0.18$, $-1+6z^2+64z^3<0$ at $0.18$, and $(1-D)^2>y_{\max}$.
  - Outward checks: $1-(1+r)/4<0.744304$ and $0.48860<(1-r)/2<0.48861$.
  - The closing identity holds exactly, and the tangent inequality (2) holds on a 20,000-point grid.
- **Part B.** A float scan over $D$ (Claim 4).
- **Part C.** The generalized Lipschitz estimate holds in all 2,252,496 cases: $c\in\{1/2,1,3/2,2\}$, arrays of length at most 7, entries at most 3.
- **Part D.** In 400 random blocks ($B\in[60,220]$, $v\le5$), the explicitly built two-ended subsequences are valid common subsequences with no crossing. The expected-shortfall identity is exact in 300 random cases.

These finite checks test local mechanics and constants only. The asymptotic regularity and the compactness argument were checked by hand, by one referee. Before promotion I recommend a second independent pass, or formalization, focused on §1 (all-subinterval regularity) and on the order of limits.

The earlier attempt `2026-12-13-claude-opus-5-5-scale-separated-barrier.md` explicitly left Claim 1 unrefereed; this file fills that gap. Nothing here was Lean-checked.

## Dead ends

- **Hunting for a counterexample family.** Multi-scale families such as $(0^a1^a)^{n/2a}$ with geometrically spaced $a$ have pairwise LCS $(1/2+o(1))n$. They have only $O(\log n)$ members, so they are consistent with the quasipolynomial threshold in Claim 1. The class records ($v$ and $F$-values) separate their scales into distinct classes, as they should. I found no family that both fits in one class and defeats the two-ended scheme.
- **Extending the two-ended trick to $j\ge3$ words.** With three or more words, only two of them can lead from the two ends. A third word would need to be a follower on both sides, and then the consumption bound $u(2+S)+\tau<1$ fails for it. I did not find a repair, so the paper's $r_j$ for $j\ge3$ stand unchanged (Claim 3).

## References

- Target: `attempts/qary-adversarial-deletion-threshold/2026-12-12-codex-new-r1-e.md`. Follow-up: `2026-12-13-claude-opus-5-5-scale-separated-barrier.md` (its review section).
- Baseline: `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md`. Earlier deficit argument: `attempts/edit-distance-code-capacity/2026-12-11-codex-scheduled.md`. Paper: `paper/adversarial-deletion-threshold/main.tex` (Theorems 1–3, Proposition 3, Remark on near-optimality) and `REVIEW.md` (review_rounds 2).
- V. Guruswami, X. He, R. Li, "The zero-rate threshold for adversarial bit-deletions is less than 1/2," IEEE Trans. Inf. Theory 69(4):2218–2239, 2023. Version read: arXiv:2106.05250v2 (15 Nov 2022), §1.1, Theorems 1.1–1.2 and Theorem 8.5 statement.
- B. Bukh, V. Guruswami, J. Håstad, "An improved bound on the fraction of correctable deletions," IEEE Trans. Inf. Theory 63(1):93–103, 2017. Version read: arXiv:1507.01719v2 (1 Mar 2016), abstract page only (stated results: $\sqrt2-1$ binary, $1-2/(k+\sqrt k)$ for $k$-ary).
