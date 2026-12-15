---
problem: lempel-ziv-redundancy-markov
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For **every positive binary or ternary Markov matrix**, the scaled redundancy of the specified factorial LZ78 code converges exactly when the directed cycle costs are nonlattice. For **every fixed finite alphabet**, the same classification holds outside a locally finite set of matrices in the positive stochastic domain. Both conclusions allow the distribution of phrase starts to oscillate.

## Approach

I use the stack profile of [December 12](2026-12-12-codex-new-r1-e.md) and the matrix formula of [December 13](2026-12-13-codex-scheduled.md). Two different arguments address cancellation.

* At arbitrary span I continue the stack sizes as complex variables. At the imaginary axis the second derivatives split into exponential series on geometric progressions. An analytic dependence of total depth on the marks would force an impossible linear dependence among their coefficients.
* At small span I control several harmonics **relative to their own scales**. Although lower frequencies mix into higher ones, a fixed number of harmonics suffices on each compact set. This removes both genericity conditions from the earlier small-span result.

## Claims

1. **[proved]** For a positive stochastic matrix of any finite size $s\ge2$, a nonlattice source has a limit. A lattice source has no limit if every proper subset of stacks has discrete complex balance fibers as defined below. This condition always holds for $s\le3$, and also if $\operatorname{rank} P\le2$ or there are at most two distinct state phases, for arbitrary $s$.
2. **[proved]** On each compact subset of positive $s$-state stochastic matrices there is a $d_0>0$ such that every lattice source of maximal span $d<d_0$ oscillates. More precisely, for some fixed $K$ on this compact set, at least one of the harmonics $1\le k\le K$ of the length profile has modulus at least $|g(k\omega)|/2$. Only finitely many matrices on the compact set can escape this classification.
3. **[proved]** The ternary matrix in Verification has three distinct phases, full rank, varying phrase-start proportions and nonconvergent scaled redundancy.

## Details

### Inputs from the previous attempts

Take natural logs internally. Write $\pi P=\pi$, $a_{ij}=-\ln p_{ij}$, $h_i=\sum_j p_{ij}a_{ij}$, $h=\pi(h_i)_i$, $(I-P)b=(1-h_i/h)_i$, $\pi b=0$. The cycle costs generate either a dense subgroup of the real line or $d\mathbb Z$ for $d>0$. In the latter case take $a_{ij}\equiv c_j-c_i\bmod d$ and $\omega=2\pi/d$.

Here are the precise earlier results used, including the convention for the leading term. By [December 12, Claim 1](2026-12-12-codex-new-r1-e.md), for stack depth corrections $A_i$ and mark rows $T_i$,
$$
\begin{aligned}
q(x)&=\sum_i q_i(x)T_i(x+\ln q_i(x)),\\
B(x)&=\sum_i q_i(x)\{\ln q_i(x)+hA_i(x+\ln q_i(x))\},\\
\rho_n\log_2 n&=\frac{h}{(\ln2)^2}
 \left[\ln s-1-B\left(\ln\frac{nh}{\ln n}\right)\right]+o(1).
\end{aligned}                                                    \tag{1}
$$
The fixed point is unique, with entries at least $\min p_{ij}$. The argument of $B$ crosses every phase asymptotically. In the dense case the profiles are constant, giving the limit in (1). In the lattice case they are continuous of period $d$. The $-1$ is essential for the factorial code.

For clarity, [December 13, Claim 1](2026-12-13-codex-scheduled.md) gives the following data. Write $M_\ell=(p_{ij}^\ell)$,
$$
U=\prod_{\ell=2}^{\infty}(I-M_\ell)^{-1},\quad
w=\pi U,\quad (V_F,V_G)=U^{-1}(\mathbf1,(P-I)P),
\quad (\alpha_j,\beta_j)=w_j((V_F)_j,(V_G)_{j*}/h).
$$
The order is increasing from left to right. In particular
$\sum_j\alpha_j=1$, $\sum_j\beta_j=0$. The means of $(hA_i,T_i)$ are $(hA_*+hb_i,t)$, given explicitly by (2) there. For $k\ne0$ the coefficient of $e^{\mathrm i k\omega x}$ is
$$
g(k\omega)\sum_j e^{\mathrm i k\omega(c_i-c_j)}(\alpha_j,\beta_j),
\qquad
g(u)=\frac{\Gamma(1-\mathrm i u)}{\mathrm i u(1+\mathrm i u)}.       \tag{2}
$$
These inputs use Markov renewal at returns, with the ordinary key renewal theorem [2, Thm. A.7]. They include the adaptive stack-size concentration and the inversion at the incomplete last phrase. They do not assume the two starting-state profiles in [1] agree.

### Claim 1. Analytic functions of stack size

On the open right half-plane $H$ use the principal logarithm and put
$$
L_i(z)=z(\log z+hA_i(\log z)),\quad G_i(z)=zT_i(\log z),
\qquad F_i(z)=z e_i-G_i(z).
$$
Here $e_i$ is a unit row. These are functions of the **limiting profiles**, distinct from the finite-Poisson means in the earlier attempts. A balance fiber for $J$ is
$$
\left\{z\in H^J:\sum_{i\in J}F_i(z_i)=v\right\},\qquad v\in\mathbb C^s .
$$
Discrete means every point is isolated, with the empty set allowed.

The functions are holomorphic and continuous up to the finite boundary, with value zero at zero. Indeed
$|g(u)|^2=\pi/[u(1+u^2)\sinh(\pi u)]$, so even on $|\Im x|\le\pi/2$ the oscillating series converge absolutely by a $k^{-3/2}$ bound. We will use
$$
(L_i'',G_i'')(z)=d\sum_j(\alpha_j,\beta_j)
 \sum_{n\in\mathbb Z}\lambda_{ijn}e^{-\lambda_{ijn} z},
\qquad \lambda_{ijn}=\exp(c_i-c_j+nd).                               \tag{3}
$$
Indeed multiply by $z$, take $z=e^x>0$ and unfold the Fourier integral. The coefficient from a progression is $e^{\mathrm i k\omega(c_i-c_j)}\Gamma(1-\mathrm i k\omega)$, as required by differentiating (2) twice. The zero frequency is $(1,0)$ from the log term. Local normal convergence proves the identity throughout $H$. The geometric sums give $O(1/\Re z)$ for second derivatives and hence $O(1+|\ln\Re z|)$ for first derivatives near each finite boundary point, by horizontal integration.

We use two local observations. The first applies to any irreducible closed analytic curve $C\subset H^S$, meaning a relatively closed complex analytic set of dimension one. It has a finite boundary point in $\overline H^S\setminus H^S$. Otherwise $\sum_i\Re\sqrt{z_i}$ attains a minimum on $C$, since it grows at least as $\sum_i\sqrt{|z_i|/2}$. The minimum principle on local branches and irreducibility make it constant, forcing a compact positive-dimensional analytic set, impossible by the maximum principle.

Choose such a boundary point $p$ with the fewest imaginary coordinates, indexed by $I$, and write $J=S\setminus I$. Suppose $C$ satisfies a balance equation with constant right side, and the complementary $J$ fiber at $p_I$ is discrete. Then **the projection to $I$ contains an analytic half-disc** locally of the following form:
$$
z_i=f_i(\zeta),\quad i\in I,\qquad \Re\zeta>0,
$$
where each $f_i$ extends across an interval of the imaginary axis, is imaginary there and has $f_i'(\mathrm i y)>0$ there. The lifts can be taken arbitrarily close to $p$ by shrinking the initial neighborhood. No regularity of the lifted $J$ coordinates at the boundary is asserted.

Here are the details. In the $J$ variables take a small closed ball about $p_J$ inside $H^J$ with no other solution of the limiting equation. The sphere stays free of solutions for $I$ coordinates near $p_I$ by compactness and continuity. In a sufficiently small open neighborhood $U$ of $p_I$, project the part of $C$ inside this ball to $U\setminus(\mathrm i\mathbb R)^I$. This is proper. Any loss of compactness over a compact subset would give a boundary point with **fewer** imaginary coordinates, or a point on the excluded sphere. Fibers are finite by compactness and the maximum principle. For empty $J$ the projection is just inclusion. Thus by Remmert's proper mapping theorem [3] the image is an analytic curve there. The reflection theorem for curves across a real-analytic totally real submanifold [4, Thm. 7.5] puts this image in an analytic curve through $p_I$ in $U$.

To see the half-disc assertion explicitly, take a local normalized branch of the continuation accumulating from the image. Off the totally real plane the image is relatively closed and occupies entire connected pieces of the smooth branch by the identity theorem. In the parameter disc the inverse image of the plane near the center lies on the finitely many arcs where one nonconstant coordinate has zero real part (use its local power normal form). On each such arc the other real parts vanish identically or only at isolated points, by real analyticity. An occupied piece must border a nontrivial common arc, since an entire punctured disc with positive real parts would violate the minimum principle at the center. At a regular point of this arc straighten it in the parameter disc. On the occupied side each real part is positive, so the inward normal derivatives are positive by the boundary point lemma. This gives the stated signs. Any identity among the projected coordinates on this half-disc holds on $C$ if it is holomorphic throughout $C$, by the identity theorem and finite projection.

The second observation extracts coefficients on such a half-disc. Put
$$
D=\sum_{i\in I} L_i(f_i),\qquad R=\sum_{i\in I}G_i(f_i).
$$
Suppose a holomorphic relation $P_0(\zeta,R,D)=0$ holds near a boundary arc, with the defining function holomorphic also at the boundary data. At a boundary point $\zeta_0=\mathrm i y$ write $(a,b_0)$ for its derivatives in $(D,R)$ evaluated there, with $b_0$ a column. Set $r_i=f_i'(\zeta_0)>0$, $\epsilon=e^{-Nd}$ and evaluate the twice differentiated identity at $\zeta_0+\epsilon t'$, $t'>0$, after multiplying by $\epsilon$. All products of first derivatives disappear in the limit by the logarithmic bound. Along a subsequence choose simultaneous limits $\theta_{ijn}$ of
$\exp(-\lambda_{ijn} f_i(\zeta_0)/\epsilon)$ for the countably many triples. Each has modulus one. Shifting the index by $N$ in (3) now gives
$$
0=\sum_{i\in I,j,n}(a\alpha_j+\beta_j b_0)
    r_i^2\lambda_{ijn}\theta_{ijn}\exp(-r_i\lambda_{ijn}t').          \tag{4}
$$
The summands are dominated for each $t'>0$ by a constant times $\lambda_{ijn}\exp(-r_i\lambda_{ijn}t'/2)$. The identity holds for all $t'>0$ with the same subsequence. At each distinct rate the combined coefficient vanishes by uniqueness of the Laplace transform. For example, weight the atomic measure by $e^{-\text{rate}}$, push forward by $u=e^{-\text{rate}}$ and use polynomial density on $[0,1]$.

In particular if $I$ is a singleton, (4) gives
$$
\sum_{j:c_j\equiv c\bmod d}(a\alpha_j+\beta_j b_0)=0
\quad\text{for every phase }c.                                      \tag{5}
$$
If several indices occur, exclude the countably many isolated points of the arc at which any two rates agree without agreeing identically there. Identical agreement implies $f_i=u f_l+\mathrm i v$ for real $u>0,v$. **If the curve contains a point with all coordinates positive real**, the extended identity gives $v=0$. Consequently for equal rates the phase factors in (4) coincide exactly, since $\lambda_{ijn}f_i=\lambda_{lj'n'}f_l$. Divide each grouped coefficient by its common rate and phase factor, then sum over one representative rate per orbit under multiplication by $e^d$, e.g. rates in $[1,e^d)$. Each pair $(i,j)$ occurs once. The result is
$$
0=\sum_{i\in I}r_i\sum_j(a\alpha_j+\beta_j b_0)=a\sum_{i\in I}r_i.      \tag{6}
$$

### Excluding cancellation under the discrete-fiber condition

Suppose $B$ is constant, say $B_*$, and put $Z=\sum_i z_i$. The positive points $z_i=e^x q_i(x)$ satisfy
$$
\sum_i F_i(z_i)=0,\qquad \sum_i L_i(z_i)=Z(\log Z+B_*).               \tag{7}
$$
The balance set is smooth of dimension one near these points. Indeed $G_i'(z_i)$ is a probability row with entries at least $\min p_{ij}$ by the stack increment bound in December 12, Claim 1, taking a difference quotient. The Jacobian on variations with zero sum is therefore invertible by strict contraction, and the equations sum to zero identically. Take the closed irreducible component through one such point. It is a curve, and the second identity holds throughout it by analytic continuation from the positive arc.

Apply the half-disc observation to this curve. Near the chosen limiting tuple we can eliminate $z_J$ to obtain a holomorphic relation between the projected coordinates, $R$ and $D$, **monic polynomial in $D$**. Indeed treat $z_I,R$ as independent parameters and impose
$$
\sum_{j\in J} F_j(z_j)=R-\sum_{i\in I}z_i e_i,\qquad
D=Z(\log Z+B_*)-\sum_{j\in J}L_j(z_j).
$$
For nonempty $J$, $\Re Z>0$ locally. Use the same small ball and sphere argument for the independent parameters. The projected graph in $(z_I,R,D)$ is analytic by proper mapping, and its vertical fiber at the limiting parameters is a single point. Some defining function therefore restricts to a nonzero germ in $D$ on this vertical line. Weierstrass preparation gives the polynomial. For empty $J$ simply use the length equation on the arc, avoiding $Z=0$ (the sum has positive derivative there, so zeros are isolated). Substituting the $f_i$ gives the relation used in (4).

If necessary differentiate the polynomial in $D$ repeatedly **before** substitution, stopping at the last consecutive derivative that vanishes identically after substitution. Its next derivative cannot vanish on a whole boundary interval, by continuity and Schwarz reflection of zero boundary values. Thus $a\ne0$ on an open subinterval, contradicting (6). This proves the sufficient condition.

### Why the condition holds in the claimed cases

Let $M$ be the complex span of the rows $\sum_{j:c_j\equiv c}\beta_j$. The centered parts $G_i(z)-zt$ lie in $M$ by (2). For a proper subset $S$, the rows $e_i-t$ for $i\in S$ are independent since $t$ is strictly positive outside $S$. Thus each balance fiber lies in an affine space with direction
$$
\{u:\ \sum_{i\in S} u_i(e_i-t)\in M\}.
$$
If $\dim M\le1$ this is at most a line, with real direction when it is a line, since the data are real. More generally **no nonconstant real-direction affine line segment** can belong to a proper balance fiber. Indeed, if $z_i=z_i^0+u_i\tau$ with real $u\ne0$, continue the identity throughout the vertical strip or half-plane where all real parts are positive, taking $z^0$ in the domain. Set $\tau=\mathrm i e^{x+Nd}$, divide by $\tau$ and send $N\to\infty$. By boundary continuity and periodicity this gives
$$
0=\sum_{i:u_i\ne0}u_i\left[e_i-
T_i\left(x+\ln|u_i|+\mathrm i\,\operatorname{sgn}(u_i)\pi/2\right)\right].
$$
Averaging in $x$ gives the impossible linear dependence. This also handles an identity with complex parameter on a line by the one-variable identity theorem. The dimension bound applies for at most two phases by $\sum_j\beta_j=0$, and for rank at most two since $(P-I)P$ has rank $\operatorname{rank}P-1$ (the kernel of $P-I$ is spanned by $\mathbf1$ in the range of $P$).

Singleton fibers are always discrete by the line argument. For $|S|=2<s$ suppose there is a nondiscrete fiber. It contains a closed irreducible curve component, since the equations are not identically constant. Apply the half-disc observation, valid because any remaining fiber involves at most one stack. We can assume $\dim M\ge2$.

* If both coordinates are projected, an affine identity with positive real slope is impossible by the line argument, even with an imaginary intercept. Thus at a generic point no rate matches across the two coordinates. Use (4) on each scalar balance equation, with $a=0$. Separating either index as in (5) gives $M=0$.
* If just one coordinate is projected, write $j$ for the remaining index. The balance equation forces $R$ to belong to a translate, depending analytically on the projected coordinate, of the analytic curve parametrized by $F_j(z_j)$. More explicitly $v-\sum_{i\in I}f_i e_i+R=F_j(z_j)$ for the fixed fiber value $v$. Near $p_j$ the image germ is a curve by finite projection, using the ball argument above. Its singular set is locally discrete. On some boundary subinterval the left side is in its smooth locus, since otherwise it would be constant there, hence constant inside by reflection. That would force a singleton fiber to contain an arc. Apply (4) to local defining equations with differentials spanning the conormal space of this smooth image. By (5) all of $M$ must lie in its one-dimensional tangent space, a contradiction.

This proves discreteness for all proper subsets of size at most two and finishes the binary and ternary cases.

### Claim 2. Relative control of any fixed harmonic

On a compact set as in the claim all data in (2) except the phases are bounded and $t_i$ are bounded away from zero, by the product estimates and continuity in December 13. Write
$$
H_i=hA_i-hA_*-hb_i,\quad R_i=T_i-t,\quad
\ell_i=\ln t_i+hb_i,\quad
B_0=hA_*+\sum_i t_i\ell_i.
$$
For $\omega$ large the functions $H_i,R_i$ have size $O(\omega^{-3/2})$ and derivatives $O(\omega^{-1/2})$ on the strip $|\Im x|\le\pi/2-1/\omega$. This follows by summing (2) with the remaining factor $e^{-|k|}$ after using the gamma modulus formula.

On the slightly smaller strip $|\Im x|\le\pi/2-2/\omega$ solve
$$
q=t+\sum_i q_i R_i(x+\log q_i)
$$
by iteration from $t$ in a complex ball of radius $C\omega^{-3/2}$ around $t$. For sufficiently large fixed $C$ it maps the ball into itself, since log shifts have imaginary part $O(C\omega^{-3/2})<1/\omega$. Its derivative is $O(\omega^{-1/2})$ by the preceding bounds. The solution is holomorphic inside, continuous on the strip, periodic, and sums to one because the centered rows sum to zero. On the real line it coincides with (1). Taylor expansion of the log term of $B$, and substitution of the fixed point into its linear part, give throughout this strip
$$
B=B_0+\sum_i t_i (H_i+R_i\ell)(x+\ln t_i)+O(\omega^{-2}),            \tag{8}
$$
where $\ell$ is the corresponding column. Indeed the log Taylor remainder is $O(\omega^{-3})$ and each argument displacement costs $O(\omega^{-3/2}\omega^{-1/2})$.

Shift the coefficient contour of the remainder down to the lower strip edge (or take a limit from within). For every fixed $K$ this gives, uniformly over $1\le k\le K$,
$$
\frac{\widehat B(k)}{g(k\omega)}
=\left(\sum_i t_i e^{\mathrm i k\omega(c_i+\ln t_i)}\right)
 \left(\sum_j(\alpha_j+\beta_j\ell)e^{-\mathrm i k\omega c_j}\right)
 +O_K(\omega^{-1/2}).                                                \tag{9}
$$
Indeed before division the error is $O(\omega^{-2}e^{-k\pi\omega/2+2k})$. This relative estimate is the step unavailable from a real-axis first-harmonic bound.

The two weight sums without phases are both one and the absolute sums are uniformly bounded. Choose an integer $m$ so large that $2\pi/m$ times either absolute sum is below $1/8$. Apply the pigeonhole principle to the first $m^{2s}+1$ multiples starting at zero of the $2s$ angles in (9), modulo $2\pi$, using $m$ equal bins per angle. Their difference gives $1\le k\le K=m^{2s}$ for which both factors are within $1/8$ of one. For sufficiently large $\omega$ this gives the claimed lower bound.

Finally each simple directed cycle cost on the compact set is bounded, so for $d\ge d_0$ there are only finitely many lists of its integer multiples over all simple cycles. Each list determines at most one positive stochastic matrix. Indeed if two matrices have the same list, their edge costs agree up to a common positive scale $\lambda$ and a vertex coboundary, by summing differences around closed walks and comparing paths from a root. Thus one matrix is diagonally similar to $(p_{ij}^\lambda)$ for the other. The row sums are strictly on one side of one unless $\lambda=1$, contradicting spectral radius one. Then the positive diagonal similarity is scalar by uniqueness of the right Perron vector. This proves local finiteness of the possible exceptions.

## Verification

For Claim 3 take
$$
P=\begin{pmatrix}
1/2&3/16&5/16\\
1/12&1/2&5/12\\
4/5&3/40&1/8
\end{pmatrix},\qquad r=(1,3,5).
$$
Here $p_{ij}=2^{-k_{ij}}r_j/r_i$ for integer $k_{ij}$ and $k_{00}=1$, so $d=\ln2$ and $c_i=-\ln r_i$ modulo $d$. The three phases stay distinct at every positive harmonic by prime factorization. Since $\det P=-3/64$, $V_G$ has rank two and its left kernel is spanned by $w>0$. Hence $\sum_j e^{-\mathrm i k\omega c_j}\beta_j\ne0$ for every positive $k$. If $q$ were constant, averaging (1) would give $q=t$. Taking harmonics of its equation would then force the first factor in (9) to vanish for **every** positive $k$, impossible by the same pigeonhole argument. Claim 1 gives nonconvergence.

The [exact checker](code/ternary_stack_check.py) verifies the example's matrix data and compares all three mark columns and depth through derivative order ten of the stack second derivatives against a direct multinomial insertion recursion. It uses rational arithmetic. These finite checks do not establish noncancellation. The proofs above are analytic and unrefereed. The problem has `lean_status: pending` and I found no paired frozen Lean statement.

## Dead ends

The direct attempt for all alphabet sizes runs into the proper-subset fiber question. For three or more stacks in a proper subset, several imaginary coordinates can be related by an affine map with **nonzero imaginary intercept** on a shifted fiber. There need not be a positive real point there. The oscillating factors in (4) at equal rates can then differ. Also a remaining projected image can have tangent dimension greater than one. I cannot exclude a positive-dimensional fiber in general. A failure of the sufficient condition would not itself demonstrate cancellation in (1). The local finiteness argument gives no single threshold up to the boundary of the stochastic domain.

## References

* [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md), both claims, and [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), especially (1)–(4). The first proved noncancellation for constant $q$, the second for a generic binary small-span regime.
* [1] P. Jacquet and W. Szpankowski, [Analysis of Lempel-Ziv’78 for Markov Sources](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.15/LIPIcs.AofA.2020.15.pdf), AofA 2020, Theorems 2, 5–6 and Corollary 7. Also checked the [author manuscript](https://www.cs.purdue.edu/homes/spa/papers/lz78-markov.pdf), Theorems 2 and 4–5. The binary periodic contributions there do not establish that cancellation is impossible after balancing. Corollary 7 uses a different code length.
* [2] S. Janson, [Renewal theory in the analysis of tries and strings](https://arxiv.org/pdf/0912.2174), Appendix A, Theorem A.7.
* [3] J.-P. Demailly, [Complex Analytic and Differential Geometry](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf), Chapter II, local parametrization, irreducible components and Remmert's proper mapping theorem.
* [4] D. Dumas, [Skinning maps are finite-to-one](https://arxiv.org/pdf/1203.0273), §7.4, Theorem 7.5, the continuation theorem of Chirka and Alexander. The totally real manifold used here is just a linear plane.
* I searched for “Lempel-Ziv 78 Markov sources redundancy oscillation 2026 Jacquet Szpankowski”, “LZ78 Markov source periodic fluctuations redundancy digital search trees” and “reflection principle complex analytic sets totally real boundary Chirka”. I found no prior classification for all positive binary or ternary sources or local finiteness result for the cancellation question. This is a limited literature check.
