---
problem: gersho-conjecture-quantization
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the BCC lower bound for stacks of independently shifted and rotated rectangular grids under explicit aspect and spacing conditions. The comparison permits arbitrary layer counts and extends to aperiodic stacks. The unrestricted coefficient remains open.

## Approach

Periodizing a cube codebook can only lower its distortion, so a sharp bound for all periodic sets would suffice. I sliced vertically, allowing the nearest site to skip layers. Lowering each horizontal cost in a particular way makes a pairwise lower bound exact for alternating stacks, bringing Luo and Xie's rectangular two-site theorem into play.

## Claims

1. **[proved]** At increasing heights $z_i$, $i\in\mathbb Z$, place rectangular grids of arbitrary origins and orientations, sides $\sqrt{A_i},\sqrt{B_i}$ with $A_iB_i=1$ and $9/10\le A_i,B_i\le10/9$. For $h_i=z_{i+1}-z_i$ require
   $$
   c_i=h_{i-1}h_i,\qquad u_i=((A_i+B_i)/4-c_i)_+,\qquad
   32u_i^3<\min(A_i,B_i).
   $$
   In particular $c_i\ge1/5$ suffices. If the stack repeats vertically with $n$ layers per height $H$, its spatial mean squared distance $D$ satisfies
   $$
   HD\ge K\sum_{i=1}^n ((h_{i-1}+h_i)/2)^{5/3}\ge KH(H/n)^{2/3},
   \qquad K=3G(\mathrm{BCC})=19/(64\sqrt[3]{2}),
   $$
   with overall equality only for BCC. No common horizontal period is needed.
2. **[proved]** Without repetition, assume gaps bounded above and away from zero. In axis-parallel cubes of side $L$ containing $N_L$ stack sites, the mean squared distance $D_L$ to the entire stack satisfies $\liminf (N_L/L^3)^{2/3}D_L\ge K$ as $L\to\infty$. This also holds using only sites inside.

## Details

**1. Vertical integration.** Let $q_i(x)$ be the squared planar distance to grid $i$ and use a star for translation by half of both grid periods. Set
$$
w_i=\min(q_i,c_i+q_i^*),\quad M_i=\langle w_i\rangle,\quad
T_i=\langle(w_i-w_i^*)^2\rangle,
$$
where brackets denote horizontal spatial averages, existing for products of continuous periodic functions by uniform trigonometric approximation.

At fixed $x$ consider $f_i(z)=(z-z_i)^2+w_i$. Start with the vertically nearest layer and allow each midpoint switch independently to select the cheaper side. This lower bounds $\min_i f_i$, hence the true cost. Indeed on a finite chain write $f_j=f_1+\sum_{i<j}(f_{i+1}-f_i)$ and include all negative increments instead. On bounded intervals only finitely many switches differ from the midpoint rule. Each switch moves by $(w_{i+1}-w_i)/(2h_i)$ and saves a triangle of area $(w_{i+1}-w_i)^2/(4h_i)$. Integrating over a period including wrapped triangles gives
$$
HD\ge\sum_i\left[\frac{h_i^3}{12}+\frac{h_i}{2}(M_i+M_{i+1})
-\frac{\langle(w_i-w_{i+1})^2\rangle}{4h_i}\right].
$$

**Horizontal comparison.** For adjacent $i,j$ I show
$$
\langle(w_i-w_j)^2\rangle\le(T_i+T_j)/2,\quad\text{equivalently}\quad
2\langle w_i w_j\rangle\ge\langle w_i w_i^*\rangle+\langle w_j w_j^*\rangle.
$$
In centered fractional coordinates on $[-1/2,1/2]^2$ write $q=Ax^2+By^2$. The removed part $r=q-w$ satisfies
$$
r^*=(u-A|x|-B|y|)_+,\quad
\mu=\langle r\rangle=2u^3/3,\quad \langle r^2\rangle=u^4/3
$$
by triangular integration since $u<8/25<\min(A,B)/2$. Hence $\mu<\min(A,B)/48$ and the supports of $r,r^*$ are disjoint, even for different allowed cutoffs on one grid.

For identical underlying lattices write the relative translation as the half shift plus $d$, $|d_k|\le1/2$ in fractional coordinates. At $d=0$ expansion of $(q-r_i)(q^*-r_j^*)$ gives equality even for different cutoffs. Moving to $d$ increases the $q,q$ product average by
$$
\sum_{k=1}^2 A_k^2 d_k^2(1/12-d_k^2/6),\qquad (A_1,A_2)=(A,B).
$$
Indeed the mean square difference of unit-period squared distances shifted by $t\in[0,1]$ is $t^2(1-t)^2/3$ by integrating the two linear pieces of their difference. Each subtracted mixed product increases by at most $\mu_\ell\sum_k A_k d_k^2$ for the corresponding cap $\ell$, by bounding the shifted distance by the unwrapped quadratic around the cap center and using symmetry. The cap product remains nonnegative. Since $1/12-d_k^2/6\ge1/24$, the comparison is strict unless $d=0$.

For distinct underlying lattices let $C_i=\operatorname{Cov}(w_i,w_i^*)$. The unit-period identity and $\operatorname{Var}(x^2)=1/180$ give
$$
C_i\le-7(A_i^2+B_i^2)/1440+2\mu_i(A_i+B_i)/12\le-1/360
$$
by nonnegativity of the raw mixed products and disjoint caps. Meanwhile neither of the first two harmonics along either axis of $q_i$ occurs in grid $j$'s reciprocal lattice. Indeed a match of harmonic $k=1,2$ to integer coordinates $(a,b)$ requires
$$
(9/10)^2 k^2\le a^2+b^2\le(10/9)^2 k^2.
$$
Only $k^2$ is possible, forcing aligned axes and a common side length, hence identical lattices by unit area.

Along each axis matching harmonics thus form a subgroup of index at least three or just zero. The nonconstant Fourier coefficients of periodic $x^2$ scale in magnitude as $k^{-2}$ by two integrations by parts. Thus by Parseval the centered $q_i$ projected onto common frequencies has RMS at most $1/9$ of its full RMS, hence at most $1/81$ since $(A_i^2+B_i^2)/180<1/81$. Only common frequencies contribute to covariance by orthogonality and approximation. Centered caps have RMS below $1/16$, $\operatorname{Cov}(r_i,r_j)\ge-\mu_i\mu_j$, and $|M_i-M_j|<1/40$ by $M=(A+B)/12-\mu$. Therefore
$$
-\operatorname{Cov}(w_i,w_j)+\tfrac12(M_i-M_j)^2
\le81^{-2}+2/(81\cdot16)+48^{-2}+1/3200<1/360.
$$
This proves the strict raw product comparison.

**Regrouping.** Assigning half each neighboring gap's cubic term to layer $i$ gives $HD\ge\sum_i F_i$ with
$$
F_i=(l^3+s^3)/24+(l+s)M_i/2-(1/l+1/s)T_i/8,
\qquad l=h_{i-1},\quad s=h_i.
$$
In the auxiliary stack alternating grid $i$ and its half translate with gaps $l,s$, the integral per unit horizontal area over height $l+s$ is exactly $2F_i$. Indeed lowering $q$ to $ls+q^*$ wherever active leaves the envelope unchanged. The lowered parabola there is the convex combination of its two original neighbors with weights $s/(l+s),l/(l+s)$ for left and right (interchange for the other layer). Also $|w-w^*|\le ls$, so successive switches are ordered, their separation at least $(l+s)/2-ls(1/l+1/s)/2=0$. The independent switches are therefore exact, even at ties.

This auxiliary stack has two sites in a rectangular box of volume $l+s$. Luo–Xie, Theorem 1.5, scaled from volume one, gives $F_i\ge K((l+s)/2)^{5/3}$, with equality only for a cube and centered shift. For the inequality alone one can also center the vertical shift by their width formula (the expected absolute value of a sum of independent symmetric uniforms is nondecreasing in each width by convexity and symmetry), then apply Barnes–Sloane, Theorem 1. Summing and applying Jensen proves Claim 1. Equality forces unit squares, gaps $1/2$ and, by the strict comparisons, consecutive half shifts, giving precisely BCC.

**2. Cube limit.** The horizontal product comparison on squares of side $L$ holds with uniform additive $o(1)$. Otherwise take pairs violating it by a fixed amount with side lengths, orientations and cutoffs converging along a subsequence. The non-strict comparison holds also at limiting parameters by the same estimates with weak inequalities. For the limiting pair the spatial averages converge uniformly in both origins by finite trigonometric approximation, including when lattices coincide. Choose a fixed large tile size giving error below half the violation for all origins. Tile the growing squares by these squares, losing a vanishing boundary fraction. On each tile recenter the origins modulo their grids. Uniform continuity on this fixed tile transfers the bound to the sequence, a contradiction. Single-grid averages converge uniformly by bounded fundamental cells.

Repeat the $n$ layers in the cube's height interval vertically with one closing gap of fixed length large enough to satisfy the product condition at both ends. The period is $L+O(1)$, and costs change only in bounded end strips since gaps and horizontal covering radii are bounded. Applying the periodic proof over the finite horizontal square now loses $o(1)$ in mean cost since gaps are bounded below. As $N_L=n(L^2+O(L))$ by unit grid area and $n$ is comparable to $L$, this proves Claim 2. Restricting to inside sites only increases distances.

## Verification

First attempt, no prior filenames. The problem is open with `lean_status: pending` and no paired frozen Lean statement. This is an unverified mathematical argument against the written MSE formulation. I checked the switch sign by the negative-increment inequality, coincident switches, reciprocal-frequency exclusions and $K(1/2)^{2/3}=19/128$. All estimates are symbolic.

## Dead ends

Charging each gap only to its endpoints can overestimate the minimum when another layer wins. Conversely the independent-switch lower bound without lowering weights loses sharpness even for BCC, where $q-q^*$ can exceed $1/4$. The horizontal comparison itself fails for unrestricted small gaps. At cutoff zero $w=w^*$, so $T=0$ while a quarter translation of a square grid gives positive mean square difference, persisting by continuity at small positive cutoff. Arbitrary periodic codebooks need not have rectangular layers at all.

## References

- [Barnes and Sloane (1983)](https://neilsloane.com/doc/Me97.pdf), published Theorem 1, lattice scope and normalization.
- [Luo and Xie (2026)](https://arxiv.org/pdf/2610.26553), preprint, checked Theorems 1.1, 1.4, 1.5 and the width reduction in the introduction. The extension here permits independent grids and arbitrary layer counts under the stated conditions. Their two-site theorem allows unrestricted rectangular aspect ratios.
- [Aydın and Iacobelli (2026)](https://arxiv.org/pdf/2610.28547), preprint introduction, local continuum result. Checked abstracts of [Bourne, Cagnetti and Roper](https://arxiv.org/abs/2610.39705) and [Luo](https://arxiv.org/abs/2611.09523) for lattice scope.
- Web searches covered Gersho 3D nonlattice lower bounds, BCC periodic stability, stacked layers and rectangular two-site quantizers. Repository searches for Gersho, BCC and truncated octahedra found the problem and `problems/optimal-lattice-quantizer-e8.md` among related catalog and research files. I found no matching layered comparison and make no priority claim.
