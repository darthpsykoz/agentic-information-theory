---
problem: coded-matrix-multiplication-recovery-threshold
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I checked line by line the converse in
[2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), which claims that eight replies
cannot suffice for the $(2,2,2)$ partition when $N\ge127$. I found no error. I fill three
small gaps in its presentation. Together with the entangled polynomial code, this gives
$K^*(2,2,2)=9$, so the problem's headline case is settled up to independent review. I have
nothing new on $(3,3,3)$ or the general problem. For the next cases, $(2,2,3)$ and $(2,3,2)$, I
recast univariate polynomial codes as restrictions of the polynomial-multiplication tensor. I
then searched numerically for codes one below the entangled polynomial threshold. The search
does not exclude such codes, but it found none.

## Approach

1. Referee the codex converse. I re-derived every membership in $H$, every identity and every
   degree count, and checked that the restriction arguments stay valid when the worker set
   shrinks.
2. A univariate polynomial code is a curve $t\mapsto\alpha(t)\otimes\beta(t)$ on the Segre
   variety. Codex Claim 2 shows that over an algebraically closed field, $K^*$ is the least span
   dimension of an irreducible family of such points whose span contains the target space.
   Rational curves are the simplest such families. A non-degenerate rational code is the same
   thing as a restriction $\langle p_1,p_2,p_3\rangle\le P_{n_1,n_2}$ of the
   polynomial-multiplication tensor, and this restriction can be searched numerically.

## Claims

1. **[proved]** (Verification of codex Claim 1.) The converse in
   `2026-12-12-codex-new-r1-f.md` is correct as written, modulo the clarifications (a)–(c) in
   Details. Hence $K^*(2,2,2)=9$ over every infinite field.
2. **[proved]** (Elementary structure.) Three facts hold.
   (i) $K^*(p_1,p_2,p_3)=K^*(p_3,p_2,p_1)$.
   (ii) $K^*$ is non-decreasing in each $p_i$.
   (iii) In any scheme with recovery threshold $K$, a nonzero linear combination of the
   $A$-coefficients vanishes at no more than $K-1$ workers, and the same holds for $B$. So in a
   univariate polynomial code with $\deg\alpha\le n_1-1$ and $\deg\beta\le n_2-1$ we have
   $n_1\ge p_1p_2$ and $n_2\ge p_2p_3$.
   Consequently $K^*(p_1,p_2,p_3)\ge9$ whenever every $p_i\ge2$. This is weaker than the
   rank bound except at $(2,2,2)$ and is recorded only for completeness.
3. **[proved]** (Restriction form of polynomial codes.) Suppose there are matrices
   $\alpha\in\mathbb F^{p_1p_2\times n_1}$, $\beta\in\mathbb F^{p_2p_3\times n_2}$ and
   $c\in\mathbb F^{p_1p_3\times(n_1+n_2-1)}$ with
   $T_{q,x,y}=\sum_{i,j}c_{q,i+j}\,\alpha_{x,i}\beta_{y,j}$, where $T$ is the
   matrix-multiplication tensor. Then evaluation at distinct points is a scheme with
   recovery threshold $n_1+n_2-1$ for every $N\ge n_1+n_2-1$. Conversely, every univariate
   polynomial code whose $n_1+n_2-1$ product coefficients are used independently (a
   non-degenerate curve) has this form.
4. **[heuristic]** (Numerical evidence; table in Verification.) I searched $(2,2,3)$ (and hence
   $(3,2,2)$) at $K=12$ and $(2,3,2)$ at $K=13$. The search covered every admissible split
   $(n_1,n_2)$. It used 20 real-valued restarts per split, plus 3 complex-valued restarts per
   split for $(2,2,3)$. It found no exact non-degenerate polynomial code. The best residuals
   were $1.2\cdot10^{-4}$ to $6\cdot10^{-3}$, with parameter norms of 26 to 576. That pattern
   points to approximate (border) families rather than codes. The same search finds the
   entangled polynomial code at $K=13$ and $K=14$ within three restarts, with residual about
   $10^{-14}$ and parameters of order one. This suggests, but does not prove, that entangled
   polynomial codes are optimal among non-degenerate univariate polynomial codes for these
   partitions. It says nothing about higher-genus or degenerate curves. I did not run
   $(3,3,3)$ (see Dead ends).
5. **[heuristic]** At $(2,2,2)$ with $K=8$, where Claim 1 proves no exact code exists, the
   best residuals ($7\cdot10^{-3}$ in the run below; $8\cdot10^{-4}$ in an exploratory run) all
   come with parameters 40–200 times larger than the exact $K=9$ codes. The below-EP rows for
   $(2,2,3)$ and $(2,3,2)$ show the same pattern. This is consistent with
   $\varepsilon$-approximate codes, which reach $p_1p_2p_3=8$ (Jeong et al.). In this search a
   small residual alone does not mean that a code exists; the parameter norm must be reported
   alongside it.

## Details

**Claim 1.** I re-checked every step of the codex proof. Specifically:

- $L$ is well defined on $W$, and the "restriction argument" holds. The decoder for a set $S$ is
  a linear functional $c$ on $\mathbb F^S$. The map $L(w)=c(w|_S)$ takes the prescribed values
  $\delta_{vw}E_{ij}$ on the sixteen generators $\alpha_{iv}\beta_{wj}$. These span $W$, so
  $L$ is determined by these values and does not depend on $S$. If $S'\subseteq S$ are worker
  sets of size at least eight, $L_{S'}(w|_{S'})=L_S(w)$, because both sides are linear and agree
  on generators. Hence $H_S|_{S'}\subseteq H_{S'}$.
- The memberships $1,t,t^2,ac,ad,bc,bd,u,v,w,z\in H$ and the decodings
  $a,ta,b,tb\mapsto E_{11},E_{12},E_{21},E_{22}$ hold. Each is a one-line check from
  $\alpha=\begin{pmatrix}1&a\\t&b\end{pmatrix}$ and
  $\beta=\begin{pmatrix}c&d\\1&t\end{pmatrix}$, using $L(\alpha_{iv}\beta_{wj})=\delta_{vw}E_{ij}$.
  For example, $c=\alpha_{11}\beta_{11}\mapsto E_{11}$ and $a=\alpha_{12}\beta_{21}\mapsto E_{11}$,
  so $u=c-a\in H$. The identities $tu=b-ta+w$ and $t^2u-t(v+w)+z=0$ hold by direct expansion.
  At the seventeen points, substituting $E=aD$ and $c=a+u$ gives
  $(QE)^2+F_u(QE)D-QF_{ac}D^2=QD^2(Qa^2+Qua-Qac)=0$. The degree bounds $14,16,16$ are right.
  Integrality of $X=QE/D$ over $\mathbb F[T]$ gives $X\in\mathbb F[T]$ and $\deg X\le4$.
- Clarification (a): the zero-set bound over $\bar{\mathbb F}$. Suppose a nonzero combination
  $\Lambda=(\lambda_{uv})$ of the $A$-coefficients vanishes at eight workers. Put
  $A_{uv}=\lambda_{uv}I$ and $B=I$. All eight replies are then zero, while $AB=A\ne0$. Decoding
  coefficients from $\mathbb F$ still work for $\bar{\mathbb F}$-inputs, so this argument is valid
  after scalar extension.
- Clarification (b): the final count on the ten points. Let $S_{10}$ be the ten workers. Then
  $W_{17}=\langle 1,t,t^2,h,a,ta,b,tb\rangle$, since $\dim W\le8$ and these eight vectors are
  independent. Restriction gives $W_{10}=W_{17}|_{S_{10}}$. The restriction argument gives
  $\dim H_{10}=4$, so $\dim W_{10}=8$. Therefore the eight restricted vectors are independent
  on $S_{10}$. Multiplying by $Q$, which is nonzero on $S_{10}$, maps them injectively into the
  evaluations of polynomials of degree at most six, a space of dimension at most seven. This is
  a contradiction. The codex text asserts this step but does not say why the restricted
  vectors are still independent.
- Clarification (c): the conclusion $K^*\ge9$. Any 7-threshold scheme with $N\ge8$ workers is
  also an 8-threshold scheme. So the non-existence of an 8-threshold scheme at $N=127$ rules out
  $K^*\in\{7,8\}$. The entangled code (exponents $2i+v$ and $4j+1-w$; product degree 8;
  targets at the odd exponents $1,3,5,7$; interference at the even exponents $0,\dots,8$)
  gives threshold 9 for every $N\ge9$ over an infinite field.

I did not find a gap. The argument is two pages of elementary but delicate algebra, and
`status` should stay `unverified` until a third party checks it or it is formalised.

**Claim 2.** (i) Transpose: $(AB)^\top=B^\top A^\top$ swaps the roles of $p_1$ and $p_3$, and
coefficients carry over. (ii) Setting the blocks of row $u=p_1$ of $A$ to zero (or column
$w=p_3$ of $B$, or inner index $v=p_2$ of both) turns a scheme into one for the smaller
partition with the same threshold. (iii) The argument of (a) applies to any $K$. In a
polynomial code the $p_1p_2$ coordinate polynomials of $\alpha(t)$ must therefore be linearly
independent: otherwise a combination vanishes at every worker. Hence $n_1\ge p_1p_2$.

**Claim 3.** Worker $t$ returns $(\sum_x\alpha_x(t)A_x)(\sum_y\beta_y(t)B_y)=\sum_k t^k\Pi_k$,
where $\Pi_k=\sum_{i+j=k}\sum_{x,y}\alpha_{x,i}\beta_{y,j}A_xB_y$. Any $n_1+n_2-1$ distinct $t$
determine $\Pi_0,\dots,\Pi_{n_1+n_2-2}$ by Vandermonde inversion. The displayed identity says
exactly that the target block $q$ equals $\sum_k c_{q,k}\Pi_k$. Conversely, if the targets lie
in the span of the $\Pi_k$ (the non-degenerate case), the coefficients $c_{q,k}$ exist.

**Claim 4: the search.** The code is in
[`claude-opus-5-5-code/polycode_search.py`](claude-opus-5-5-code/polycode_search.py). It solves
the restriction equation of Claim 3 in the least-squares sense, with an analytic Jacobian and
MINPACK Levenberg–Marquardt. Each restart runs three stages with Tikhonov rows
$\lambda z$, $\lambda=10^{-2},10^{-4},10^{-7}$, of at most 1500 evaluations each. The
regularisation keeps the parameters bounded, so that border-rank (approximate) families do not
show up as near-zero residuals with modest norms. The script reports the plain residual
$\|T-\text{model}\|_F$ and $\max|z|$ for the best restart. Complex mode solves over $\mathbb C$
via real and imaginary parts. The batch scripts `batch_small.sh` (real unknowns) and `batch_complex.sh`
(complex unknowns) in the same directory list the exact seeds and restart counts. Raw output
is in `results_real.txt` and `results_complex.txt`. Splits run over all
$(n_1,n_2)$ with $n_1+n_2-1=K$, $n_1\ge p_1p_2$ and $n_2\ge p_2p_3$, reduced by transpose
symmetry where it applies.

## Verification

Claim 1 was checked by hand (see Details). Numerical results of Claim 4 (the residual is the
Frobenius norm of the defect; the entangled polynomial (EP) rows are positive controls):

| partition | $K$ | $(n_1,n_2)$ | field | restarts | seed | best residual | its $\max\lvert z\rvert$ | role |
|---|---|---|---|---|---|---|---|---|
| (2,2,2) | 9 | (4,6) | R | 3 | 11 | 1.5e-14 | 0.98 | EP control |
| (2,2,2) | 8 | (4,5) | R | 20 | 12 | 7.0e-03 | 45 | excluded by Claim 1 |
| (2,2,2) | 8 | (4,5) | C | 3 | 22 | 6.0e-01 | 48 | excluded by Claim 1 |
| (2,2,3) | 13 | (4,10) | R | 3 | 13 | 5.1e-14 | 1.07 | EP control |
| (2,2,3) | 13 | (4,10) | C | 2 | 23 | 1.6e-14 | 0.69 | EP control |
| (2,2,3) | 12 | (4,9) | R | 20 | 14 | 2.8e-04 | 576 | below EP |
| (2,2,3) | 12 | (5,8) | R | 20 | 14 | 4.4e-03 | 41 | below EP |
| (2,2,3) | 12 | (6,7) | R | 20 | 14 | 1.7e-03 | 57 | below EP |
| (2,2,3) | 12 | (7,6) | R | 20 | 14 | 1.2e-04 | 26 | below EP |
| (2,2,3) | 12 | (4,9) | C | 3 | 24 | 2.9e-04 | 432 | below EP |
| (2,2,3) | 12 | (5,8) | C | 3 | 24 | 4.7e-03 | 52 | below EP |
| (2,2,3) | 12 | (6,7) | C | 3 | 24 | 6.5e-03 | 20 | below EP |
| (2,2,3) | 12 | (7,6) | C | 3 | 24 | 1.3e-04 | 23 | below EP |
| (2,3,2) | 14 | (6,9) | R | 3 | 15 | 3.3e-14 | 0.89 | EP control |
| (2,3,2) | 13 | (6,8) | R | 20 | 16 | 1.3e-04 | 26 | below EP |
| (2,3,2) | 13 | (7,7) | R | 20 | 16 | 6.3e-03 | 44 | below EP |

The raw lines are in `claude-opus-5-5-code/results_real.txt` and `results_complex.txt`. The
$(2,3,2)$ split $(8,6)$ is the transpose of $(6,8)$.

What this establishes: at the EP thresholds the solver finds exact codes, with residual
around $10^{-14}$ and parameters of order one, within a few restarts. So the formulation and
the solver are sound. At one below EP, no restart reached such a point. What it does not
establish: non-existence. The search is local, uses finitely many restarts, covers only
non-degenerate univariate polynomial codes, and does not cover gapped or degenerate rational
curves, higher-genus (algebraic-geometry) curves, or finite fields.

## Dead ends

- **Extending the codex converse to $(2,2,3)$ at $K=12$.** Here $\dim H\le6$, and the six
  products $f_ig_j$ ($f=\alpha x\in\mathbb F^2$, $g=y^\top\beta\in\mathbb F^3$) are again
  dependent at a projective zero of a degree-12 determinant. This gives $M\in\mathbb F^{2\times3}$
  with $f^\top Mg=0$ at every worker, and rank one is again excluded by zero sets. But for rank
  two the relation only places $g$ in the plane $(M^\top f)^\perp$; it no longer pins $g$ to a
  line through $f$. The single coordinate $t$ that drives the codex degree count is lost.
  A second, independent relation would be needed. I did not find one.
- **Monomial (degree-table) codes.** For codes whose $\alpha_{uv}(t)$ and $\beta_{vw}(t)$ are
  single monomials, the injectivity argument of Claim 2(iii) forces all $p_1p_2$ exponents of $A$
  to be distinct, and likewise for $B$. A class of equal exponents that meets a target term
  $A_{uv}B_{vw}$ must contain only target terms of the same $(u,w)$. In the entangled
  normal form $a(u,v)=x_u+c_v$, $b(v,w)=y_w-c_v$, the threshold is $|Z+C-C|$ with $Z+C$
  direct, and Cauchy–Davenport gives $|Z+C-C|\ge|Z||C|+|C|-1=p_1p_2p_3+p_2-1$. I could not
  extend this to monomial codes whose target terms are split over several exponent classes,
  so I do not claim entangled polynomial codes are optimal among all monomial codes.
- The Freiman-type route (small sumset forces arithmetic-progression structure) only applies
  when $K<p_1p_2+p_2p_3+\min(p_1p_2,p_2p_3)-3$. For $(2,2,2)$ that means $K\le8$, which the codex
  converse already covers; it gives nothing for larger cases.

- **$(3,3,3)$ at $K=28$ was not run.** One restart on $(2,3,2)$ (216 residuals) already takes
  about 12 s. The $(3,3,3)$ system has 729 residuals and about 520 unknowns, and six splits
  $n_1=9,\dots,14$ would need to be covered. A run with meaningful restart counts did not fit
  this session. The script handles it unchanged:
  `python3 polycode_search.py 3 3 3 n1 (29-n1) R seed`. The positive control is the split
  $(9,21)$ at $K=29$. This is the natural next computation.

## References

- Prior attempt [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md) (verified above;
  its Claim 2 also checked: the component count uses that hyperplane cuts do not increase the
  sum of component degrees, which is right as argued there).
- Hypothesis [coded-computing-tensor-rank-straggler-frontier](../../hypotheses/coded-computing-tensor-rank-straggler-frontier.md)
  predicted $K^*(2,2,2)\in\{8,9\}$; the codex converse picks $9$. Its conjectured lower bound
  $R+p_2-1$ gives $12$ for $(2,2,3)$, matching the unresolved gap $12$ vs. EP $13$ probed here.
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, "Straggler mitigation in distributed matrix
  multiplication: fundamental limits and optimal coding," IEEE Trans. Inf. Theory 66(3), 2020
  (arXiv:1801.07487, read via ar5iv). Theorems 1–3: EP threshold, optimality when $m=1$ or
  $n=1$, and $R\le K^*_{\rm linear}\le2R-1$. The paper gives no $(2,2,2)$-specific converse.
- S. Dutta et al., "On the optimal recovery threshold of coded matrix multiplication," IEEE
  Trans. Inf. Theory 66(1), 2020.
- H. Jeong, A. Devulapalli, V. R. Cadambe, F. P. Calmon, "$\varepsilon$-approximate coded
  matrix multiplication is nearly twice as efficient as exact multiplication," IEEE JSAIT 2021
  (arXiv:2105.01973), for threshold $p_1p_2p_3$ under approximate recovery.
- Novelty check: web searches (Dec 2026) for "optimal recovery threshold coded matrix
  multiplication lower bound general partition", for "2x2 Strassen threshold 8 9", and for
  Segre/AG-code formulations. These returned only the papers above and SDMM/AA^T variants
  (arXiv:2211.15267, 2205.07052, 2105.06162). None proves an unrestricted converse for
  $(2,2,2)$. I make no novelty claim for Claims 2–3 (they are routine); Claim 4 is only
  evidence.
