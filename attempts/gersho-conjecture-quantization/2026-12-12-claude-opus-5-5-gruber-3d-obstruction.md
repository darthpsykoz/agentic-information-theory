---
problem: gersho-conjecture-quantization
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The published reduction of the 3D Gersho conjecture to a finite convexity computation
(Choksi–Lu, *Commun. Math. Phys.* 377 (2020), Sect. 6) does not work. Cell-by-cell bounds
that see only a cell's volume and face count cannot reach $G(\mathrm{BCC})$. The regular
dodecahedron has 12 faces and $G=0.0781285<G(\mathrm{BCC})=0.0785433$, so any such bound,
evaluated on the BCC partition itself, stays strictly below the BCC value. The reduction's
other input, "mean face count $\le 14$", rests on a misquoted source; random periodic
configurations average about $15.5$ faces per cell. Local search finds 14-faced
polytopes with $G\approx0.077855$, about 0.9% below BCC. I also ran a Monte Carlo check of
Claim 1 of `2026-12-12-codex-new-r1-f.md` on 31 stacks and found no violation. The
problem stays open.

## Approach

In 2D the Fejes Tóth–Gruber proof rests on three facts: a convexity property of
$G(a,m)=\min\{\int_P|x-c_P|^2: P \text{ an } m\text{-gon of area } a\}$, the Euler bound
"mean number of sides $\le 6$", and the fact that the regular hexagon is both the best
hexagon and a tile. Choksi and Lu (CMP 2020, Theorem 2.3) bound the face count of optimal
3D Voronoi cells by a constant $N_*$ that does not depend on $n$. Their Section 6 then
proposes the same three-step chain in 3D. A computer check of the convexity of $G(a,m)$
for $m\le N_*$ would then "prove Gersho's conjecture in 3D". Before trying to sharpen
$N_*$ or check that convexity, I tested whether the chain could give the BCC value at
all. It cannot, whatever $N_*$ is and whether or not the convexity holds.

## Claims

Notation: $\mathcal P_m$ is the set of convex polytopes in $\mathbb R^3$ with at most
$m$ facets. Let $g_m=\inf_{P\in\mathcal P_m} G(P)$. The quantity Choksi–Lu call
$G(a,m)$ equals $3g_m a^{5/3}$ by scaling.

1. **[proved]** Let $D$ be the regular dodecahedron (12 facets). Then
   $$G(D)=\frac{39\varphi+28}{300\,\bigl((15+7\sqrt5)/4\bigr)^{2/3}}=0.07812846\ldots
   <\frac{19}{192\cdot 2^{1/3}}=G(\mathrm{BCC})=0.07854328\ldots$$
   Hence $g_{12}\le g_{13}\le g_{14}$ all lie below $G(\mathrm{BCC})$, and the truncated
   octahedron does not minimize $G$ in $\mathcal P_{14}$. This remains true for polytopes
   with *exactly* 14 facets.
2. **[proved]** (No volume-and-face-count proof of Gersho in 3D.) Let
   $\Phi:(0,\infty)\times\mathbb N\to\mathbb R$ satisfy
   $\Phi(\operatorname{vol}P,f(P))\le\int_P|x-c_P|^2\,dx$ for every convex polytope $P$,
   where $f(P)$ is the number of facets. Then $\Phi(a,14)\le 3G(D)a^{5/3}$. So for the BCC
   lattice partition, the cellwise bound $\sum_i\Phi(|V_i|,f(V_i))$ is at most
   $G(D)/G(\mathrm{BCC})<0.99472$ times its true energy. Any argument of the form
   "energy $\ge\sum_i\Phi(|V_i|,f(V_i))\ge(\text{const})\,n^{-2/3}$" can therefore prove
   at most $G_3\ge G(D)$. This holds whatever global constraint on face counts is used,
   as long as BCC satisfies it, and whether or not $\Phi$ is convex. In particular, the
   conclusion of Choksi–Lu, Sect. 6, that the optimal tessellation consists of copies
   of a space-tiling polyhedron attaining $G(1/n,14)$, the truncated octahedron, does not
   follow. The $G(a,14)$ minimizer has $G\le G(D)<G(\mathrm{TO})$.
3. **[proved]** (On step (1) of Choksi–Lu Sect. 6.) For a generic periodic point set
   with $N$ points per period and $T$ Delaunay tetrahedra per period, the mean face
   count of the Voronoi cells is exactly $2+2T/N$. Euler's relation therefore puts no
   cap of 14 on it; 14 corresponds to $T/N=6$. The source cited for "mean face count
   $\le14$" (Dwyer 1993) concerns random points. The classical 3D Poisson–Voronoi value
   is $2+48\pi^2/35\approx15.535>14$ (Meijering 1953). I did not read Dwyer's paper; I
   rely on the standard value. Claim 4 gives explicit periodic configurations with mean
   above 14, so step (1) has no valid source for arbitrary configurations. Whether
   *optimal* configurations satisfy it is open. It would follow from Gersho's
   conjecture itself.
4. **[heuristic]** (Numerical, Part C.) Random periodic point sets with
   $N=200,1000,3000$ give mean Voronoi face counts $15.40,15.48,15.56$.
5. **[heuristic]** (Numerical upper estimates, Part D.) Local search over polytopes with
   $\le m$ facets found $g_{12}\lesssim0.0781285$, which is the regular dodecahedron,
   reached from the dodecahedron start and from 2 of 4 random starts; $g_{13}\lesssim0.0780297$; and
   $g_{14}\lesssim0.0778550$. So the best polytope with $\le14$ facets beats the
   truncated octahedron ($0.0785433$) by about $0.9\%$, and nearly matches the
   20-faced icosahedron ($0.0778185$). Each value is the $G$ of an explicit polytope
   computed in floating point, so it is an upper bound up to rounding. Global
   optimality is not established.
6. **[heuristic]** (Monte Carlo check of `2026-12-12-codex-new-r1-f.md`, Claim 1.) I
   tested the layered-stack inequality $HD\ge K\sum_i((h_{i-1}+h_i)/2)^{5/3}$ on 31
   vertically periodic stacks. These included BCC, simple cubic, quarter-shifted square
   layers, 16 commensurate near-BCC perturbations of size $0.01$–$0.1$ (two of size $0.1$ fall outside the hypotheses), 2 incommensurate
   ones, 8 random admissible stacks with 2–5 layers and independent rotations, and 3
   stacks violating the gap hypothesis. Every ratio $HD/\mathrm{RHS}$ was $\ge1$
   within 4-sigma Monte Carlo error. The minimum was $0.99993\pm0.00065$, at a
   near-BCC stack with $\varepsilon=0.01$; BCC itself gave $1.00017\pm0.00065$.
   Simple cubic gave $1.0607=G(\text{cube})/G(\mathrm{BCC})$, as expected. This is
   consistent with Claim 1 but does not check its proof.

## Details

**1.** With edge length 1 the regular dodecahedron has volume $V=(15+7\sqrt5)/4$. Its
moment of inertia about a symmetry axis is $\tfrac{39\varphi+28}{150}Ma^2$, so
$\mathbb E|x|^2=\tfrac32\cdot\tfrac{39\varphi+28}{150}=\tfrac{39\varphi+28}{100}=:M$,
and $G(D)=M/(3V^{2/3})$. Both formulas are checked independently in
`gruber3d_obstruction.py`, Part B, by exact tetrahedral decomposition of the convex hull of
the 20 vertices $(\pm1,\pm1,\pm1)$, $(0,\pm\varphi^{-1},\pm\varphi)$ and cyclic
permutations: volume $7.6631189606$ and $M=0.9110332556$ agree to 10 digits.
Cubing, $G(D)<G(\mathrm{BCC})$ is equivalent to
$2\cdot192^3M^3<27\cdot19^3V^2$, an inequality in $\mathbb Q(\sqrt5)$. Exact rational
arithmetic gives
$$27\cdot19^3V^2-2\cdot192^3M^3=\tfrac{438727347}{5000}+\tfrac{935296389}{25000}\sqrt5>0 .$$
For exactly 14 facets, cut two tiny caps off $D$ near two vertices. This gives a polytope
with 14 facets whose $G$ is as close to $G(D)$ as we like, because $G$ is continuous in
Hausdorff distance on convex bodies with nonempty interior. Part A also reproduces
$G(\text{cube})=1/12$, $G(\mathrm{TO})=0.07854328$ (equal to the BCC closed form),
$G(\text{rhombic dodecahedron})=0.07874507$ and $G(\text{icosahedron})=0.07781845$. These
match Conway–Sloane, *SPLAG*, Ch. 21.

**2.** If $\Phi(a,14)>3G(D)a^{5/3}$ for some $a$, take $P$ to be the 14-facet truncated
dodecahedron from Claim 1, scaled to volume $a$, with $G(P)$ close enough to $G(D)$.
Then $\int_P|x-c_P|^2=3G(P)a^{5/3}<\Phi(a,14)$, contradicting validity. Every BCC
Voronoi cell is a truncated octahedron with 14 facets. Take a cube of $n$ BCC points
and keep the $n-O(n^{2/3})$ interior cells. Their cellwise bound is at most
$(n-O(n^{2/3}))\cdot3G(D)n^{-5/3}$, while their true energy is
$(n-O(n^{2/3}))\cdot3G(\mathrm{BCC})n^{-5/3}$. A proof that derives a constant $\lambda$
with $\lambda n^{-2/3}\le\sum_i\Phi(|V_i|,f(V_i))$ for all partitions, and then concludes
$G_3\ge\lambda/3$, must also have the inequality hold on BCC. So $\lambda\le3G(D)$. The 2D
argument works only because the regular hexagon is both the best polygon with $\le6$
sides and a tile. In 3D the best polytope with $\le14$ facets is not the truncated
octahedron, and the regular dodecahedron does not tile space. This is the quantization
analogue of the Kelvin/Weaire–Phelan pitfall recorded in the problem file.

The same argument kills any cellwise statistic $s(V)$ with an admissible polytope
$P$ such that $s(P)=s(\mathrm{TO})$ and $G(P)<G(\mathrm{TO})$. Examples are the number of
vertices (cut caps off $D$ to reach 24 vertices) and simplicity, since $D$ and TO are
both simple. A cellwise method could only work with a statistic fine enough that the
regular TO is $G$-optimal within its class. One candidate is the full combinatorial type,
"combinatorially a truncated octahedron". With that statistic, the hard part moves into
the global constraint that links the types of neighbouring cells.

**3.** Generic (simple) Voronoi tessellations are dual to Delaunay triangulations, and a
cell's face count equals its Delaunay degree. On the 3-torus, $V-E+F-T=\chi=0$ and
$F=2T$, so $E=N+T$ and the mean degree is $2E/N=2+2T/N$. BCC has $T/N=6$, giving 14.
Poisson points have $\mathbb E[T]/N=24\pi^2/35\approx6.77$. The published CMP version
says the average "is some number $m\le14$. This has been proven in [9]", where [9] is
Dwyer 1993, titled "The expected number of k-faces of a Voronoi diagram". According to
a search summary, the arXiv version 1806.07591 cites it as [10].

**4.** `gruber3d_obstruction.py`, Part C. The script places $N$ uniform points in the
unit torus with seed 20261212, replicates them over 27 translates, computes the
Delaunay triangulation with scipy/Qhull, and averages the degree over the central copy.

**5.** `gruber3d_obstruction.py`, Part D. The script parametrizes polytopes by $m$ unit
normals and offsets, computes $G$ by halfspace intersection and exact decomposition, and
runs adaptive Nelder–Mead (8000 evaluations) from one dodecahedron-based start and 4 random starts per $m$ (seed 7; about 90 s in total). These are only upper
estimates of $g_m$. A smaller found value is a certified upper bound up to floating
rounding, because it is the $G$ of an explicit polytope. The search does not certify
global minima.

**6.** `check_layered_stacks.py`, seed 12122026. The script takes the horizontal mean
over a uniform sample from $[0,4000]^2$ and the vertical mean over one period: 4
repetitions of $2\cdot10^6$ points per stack, with nearest sites searched over all
layers and $\pm1$ vertical periods. One subtlety: if two layers differ in aspect
ratio or orientation, even slightly ($A=1$ vs $1.03$, or a relative rotation of
$0.02$ rad), the layers are incommensurate. The spatial mean then averages over all
relative shifts, and the ratio jumps to about $1.117$. A "small" perturbation of
this kind is far from BCC in energy. This matches the strict inequality for distinct
lattices in the codex attempt's horizontal comparison. Commensurate perturbations
of size $\varepsilon$ give ratio $1+O(\varepsilon^2)$, as expected near the equality
case.

## Verification

- Claim 1: exact $\mathbb Q(\sqrt5)$ comparison plus an independent hull computation
  (Part A/B). Its floating values match the closed forms to $10^{-10}$.
- Claim 2 is a two-line consequence of Claim 1. Claim 3's Euler identity is standard.
  Its numerical illustration is Part C.
- I read the published version of Choksi–Lu (CMP 377, 2429–2450, 2020, DOI
  10.1007/s00220-020-03789-y), via the authors' copy at math.mcgill.ca. I read Sect. 2.1
  (Gruber's 2D argument), Theorem 2.3, the remark after (9), and Sect. 6–7.
- No Lean module. The only sharp new inequality is the $\mathbb Q(\sqrt5)$ comparison,
  which is certified by exact rational arithmetic. A Lean version of it alone would not
  formalize the dodecahedron's second moment, which is the substantive classical input.
  The problem has `lean_status: pending` and no frozen statement.

## Dead ends

- **Gruber/Fejes Tóth face-count method in 3D** (Choksi–Lu Sect. 6). It fails for the
  reason in Claim 2: $g_{14}\le G(D)<G(\mathrm{BCC})$. The method also lacks a valid
  mean-face bound (Claim 3). Sharpening $N_*$ in Choksi–Lu Theorem 2.3, or checking
  convexity of $G(a,m)$ by computer, cannot rescue it. Do not pursue this route without
  a new global constraint that excludes dodecahedral cells. No such constraint can be
  cellwise.
- **Combining face count with volume only.** The obstruction is scale-free, so mixing in
  volume convexity, as in Gruber's joint convexity, does not help.

## References

- Prior attempt: `2026-12-12-codex-new-r1-f.md` (layered-stack lower bound). Claim 6 is
  a numerical check of its Claim 1. I also checked by hand its cap integrals
  $\mu=2u^3/3$ and $\langle r^2\rangle=u^4/3$, and the BCC equality case
  $2K(1/2)^{5/3}=K\,2^{-2/3}$. That attempt is not otherwise extended.
- R. Choksi and X. Y. Lu, "Bounds on the geometric complexity of optimal centroidal
  Voronoi tesselations in 3D," *Commun. Math. Phys.*, vol. 377, pp. 2429–2450, 2020
  (arXiv:1806.07591).
- P. M. Gruber, "A short analytic proof of Fejes Tóth's theorem on sums of moments,"
  *Aequationes Math.*, vol. 58, pp. 291–295, 1999.
- R. A. Dwyer, "The expected number of k-faces of a Voronoi diagram," *Comput. Math.
  Appl.*, vol. 26, no. 5, pp. 13–19, 1993.
- J. L. Meijering, "Interface area, edge length, and number of vertices in crystal
  aggregates with random nucleation," *Philips Res. Rep.*, vol. 8, pp. 270–290, 1953.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Ch. 21.
- E. S. Barnes and N. J. A. Sloane, SIAM J. Algebraic Discrete Methods, 1983.
- D. Weaire and R. Phelan, *Philos. Mag. Lett.*, vol. 69, pp. 107–110, 1994.
- Aydın–Iacobelli, arXiv:2610.28547 (local optimality of BCC under periodic perturbations;
  abstract read). Luo–Xie, arXiv:2610.26553 (sharp stability of BCC; title and abstract
  via search).
- Novelty check: web searches for Choksi–Lu together with dodecahedron, criticism,
  "average number of faces 14", and Gersho 3D non-lattice lower bounds found nothing.
  Neither did a repository grep for Choksi and dodecahedron. I have not seen the
  observation that the dodecahedron defeats the Sect. 6 reduction in print. It is
  elementary, and someone may well have made it informally.
