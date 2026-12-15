---
problem: amplitude-constrained-mimo-awgn
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: GPT-6
type: full-solution-claim
status: unverified
---

## Summary

I found no fatal gap in the mathematical proof in [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md) (called **S** below). I obtain finite optimal support for every invertible real two-by-two box channel, remove the symmetry restriction on the planar polygon, and prove a uniform, non-effective bound at bounded diameter and bounded vertex count. Separately, an optimal binary input contradicts two analytic steps in a published proof for ellipses. This does not disprove the ellipse finiteness conclusion.

## Approach

A finite set of boundary contacts makes the hull of the optimal support polygonal. To exclude an interior continuum, continue the **gradient** by shifting the Gaussian kernel. An outward edge contributes a vector parallel to its tangent at leading order. For an asymmetric polygon one must account for competitors whose outward normal changes from pointing away from the real part of the argument to pointing toward it as the argument moves. Their contribution at the switching instant can be bounded using the central Gaussian exponent.

## Claims

1. **[proved]** For any compactly supported probability law in the plane with two-dimensional polygonal support hull and finitely many support points on each edge, each isolated in the full support, the complex critical set of the Gaussian divergence potential is discrete. The hull need not have parallel pairs of sides.
2. **[proved]** For any nonempty compact planar signal constraint $K$ with finitely many capacity equality points on $\partial K$, the entire equality set in $K$ is finite. This includes every polygon, and even compact sets whose boundaries are covered by finitely many polynomially parametrized compact arcs. In particular the optimizer of the stated box problem has finite support for every invertible $H$ and $A>0$.
3. **[proved]** For convex polygons of diameter at most $D<\infty$ with at most $m$ vertices, the cardinality of the equality set has a common finite upper bound $N(D,m)$. No dependence on minimum angle, inradius or condition number is needed. For fixed positive $D$ the dependence on $m$ cannot be removed.
4. **[proved]** For standard Gaussian noise and an ellipsoid with semiaxes $a\ge b\ge\cdots>0$ in any dimension at least two, the equiprobable pair at the ends of the first axis is optimal exactly when
   $$
   b^2/2\le a^2/2-J_a(a)+J_a(0),\qquad
   J_a(x)=\mathbb E\log\cosh(a(x+Z_1)).
   $$
   In two dimensions this corrects the strict inequality in Dytso–Barletta–Kramer (DBK), Theorem 2, (15), and removes the major-axis restriction. At $(a,b)=(1/2,1/4)$ the actual entire continuation violates DBK Lemma 6, (42), and cannot be the pointwise log expectation in Lemma 5, (40).

## Details

### Claim 1. Audit of the gradient argument and removal of symmetry

Use $Q(s)=s\cdot s$ bilinearly, Hermitian norm $|s|$, and
$$
 M(y)=\mathbb E e^{y\cdot S_0-|S_0|^2/2},\qquad m(y)=\nabla M(y)/M(y),\qquad
 G(s)=\frac{1}{2\pi}\int_{\mathbb R^2} e^{-Q(y-s)/2}m(y)\,dy,
$$
where $S_0$ has the law in the claim. On real inputs $m$ is a bounded posterior mean. The gradient to be studied is $s-G(s)$, entire by local domination of the shifted kernel. Write $s=a_0+ib_0$, $R=|s|$, $E_0=-\Re Q(s)/2$. For each **actual outward** normal $n_j$ choose a unit tangent $\tau_j$, put $p_j=s\cdot n_j$, $t_j=s\cdot\tau_j$, and set
$$
 E(t)=-\Re(t^2)/2,\qquad
 L_j(s)=E(t_j)-\tfrac12(\Re p_j)_-^2,\qquad x_-=\max(0,-x).
$$
The crucial identity is
$$
 \Re p_j\le0\ \Longrightarrow\ L_j=E_0-\tfrac12(\Im p_j)^2\le E_0. \tag{A}
$$

**Equations (1)–(6) of S.** Here are the checks on convergence and the deformation. Isolated points of a compact support have positive mass. Deleting the finitely many points on one edge leaves a compact remainder a strictly positive normal distance away. In the frame $(n,\tau)$, with $h=\max n\cdot S_0$ interpreted as the support maximum, this gives
$$
 e^{-hz} M(zn+w\tau)=D(w)+O(e^{-\delta\Re z}),\quad
 D(w)=\sum_{n\cdot x=h}P(\{x\}) e^{w\tau\cdot x-|x|^2/2}
$$
for $\Re z\ge0$, $|\Re w|\le L$, also after either first derivative, uniformly in both imaginary parts. The extremes of the finite sum give two distinct real slopes and confine all zeros to a vertical strip. An upper half-plane zero exists. Indeed a zero-free $D$ has an entire logarithm with real part bounded above by $C(1+|w|)$. The mean of its real part on each centered circle is constant, so the integral mean of the absolute real part is $O(1+r)$. Its Fourier coefficients on those circles force all Taylor coefficients of degree at least two to vanish as $r\to\infty$. An affine logarithm contradicts the slopes. Real positivity and conjugation finish the argument.

Use the half-strips $y=rn+u\tau$ for $|u|\le L$ and sufficiently large $r$, as in S (3). Choose $L$ so all edge zeros have $|\Re w|<L/2$. Increase it for vertex dominance. In a vertex normal cone, if the dot products with the two incident unit directions pointing toward the vertex $v$ are both at least $L/2$, then $y\cdot(v-x)\ge L|v-x|/2$ by the positive-span description of the polygon at $v$. Isolation makes the vertex term dominate the sum of the remaining absolute weights by a factor of two for all imaginary shifts. At large distance, failure of either dot-product inequality puts $y$ in the corresponding strip core. Indeed a sequence escaping to infinity with that dot product bounded has limiting direction equal to the outward normal, since its negative is outside the cone. There are finitely many cones.

The contour shift is $ib_0$ outside the strips and $i((\Im p)n+\chi(u)(\Im t)\tau)$ inside, with $0\le\chi\le1$, zero on the core $|u|\le L/2$ and one near the ends. Turn it on by a smooth radial multiplier beyond all strip bases and the radius of any overlap. During the homotopy the core has real tangential argument, so the positive minimum of $D$ there controls the denominator. The ramps have vertex dominance. Thus $m$ stays bounded everywhere on the homotopy. Stokes on truncated balls applies to a holomorphic two-form with **no logarithm**. For fixed $s$ its lateral term tends to zero by Gaussian decay. The graph Jacobian is $O((1+R)^2)$, equal to one on the fully shifted exterior and $1+i\chi'(u)\Im t$ on each uncut strip. The frame orientation causes no sign change, since the same orthogonal change occurs in the real parameters and the form.

The exterior contributes $O(1)$ and the bounded transition region $O((1+R)^2e^{E_0+O(R)})$, using the bound $|b_0-\Phi|\le |b_0|$ on the residual shift. Above a fixed cutoff $r_1>0$ the strip contribution is
$$
 I_j=\frac1{2\pi}\int_{r_1}^\infty e^{-(r-\Re p)^2/2}
 \int_{\gamma} e^{-(w-t)^2/2}m((r+i\Im p)n+w\tau)\,dw\,dr,
 \quad \gamma(u)=u+i\chi(u)\Im t .
$$
Its magnitude is at most $C(1+|t|)\exp(L_j+L|\Re t|)$, since the normal half-line integral costs $O(e^{-(\Re p)_-^2/2})$. This bound includes $|\Re t|<L$.

**Equation (7) of S.** When $\Re p\ge cR$, $|t|\to\infty$, $\Im t\ge |t|/2$, let $w_k$ list the distinct zeros of $D$ below a fixed positive height $H_0$ in the upper half-plane, with multiplicities $d_k$. Write
$$
 B(t)=\sum_k d_k e^{-(w_k-t)^2/2},\qquad A(t)=\max_k |e^{-(w_k-t)^2/2}|.
$$
For a fixed included zero, $A\ge e^{E(t)-C_1(1+|t|)}$, with $C_1$ unchanged if the ceiling increases. Choose $H_0/2>L+C_1+1$ missing all zeros. Then
$$
 I_j=i\sqrt{2\pi}\,\tau B(t)+o(A(t)). \tag{B}
$$
Discarding $r<\Re p/2$ costs a Gaussian tail with exponent $-c'R^2$ in addition to $E(t)+O(|t|)$, uniformly even if $t=o(R)$. Straighten the ramps in their zero-free bands, then raise the bottom to $H_0$. The remaining walls and ceiling have bounded $m$, total length $O(1+|t|)$ and exponent at most $E(t)+L|\Re t|-H_0\Im t+H_0^2/2$. In the fixed swept rectangle outside circles of radius $1/|t|$ about the zeros, $|D|\ge c'|t|^{-\max d_k}$ by local factorization. On those circles one may replace $m$ by $hn+\tau D'/D$ at cost $O(e^{-\delta r}|t|^{2\max d_k})$, multiplied in the integral by at most $O(A)$ and the circle length. This controls split poles without assuming simple roots. The bottom runs left to right, giving positive residues. Multiplication by the normal integral $\sqrt{2\pi}+o(1)$ and division by $2\pi$ give (B), with uniform relative error **against $A$**, even if $B=0$.

If $t/R\to T\ne0$ then $B/A\to0$ requires $\Re((w_k-w_l)T)=0$ for some distinct zeros, by strict dominance otherwise. Moreover along any sequence $t_\ell$, after passage to a subsequence there is a fixed $1<\rho<2$ with $|B(t_\ell+v)|\ge c'A(t_\ell+v)$ throughout $|v|=\rho$. Divide each Gaussian at $t_\ell$ by $A(t_\ell)$ and extract convergent coefficients, one of modulus one. Remove the common translated factor $e^{-t_\ell v-v^2/2}$. The limiting sum of exponentials in $v$ is nonzero as a function by the Vandermonde determinant. Choose a circle avoiding its zeros and use uniform convergence there, with the corresponding maximum bounded above.

**Equations (8)–(10) of S and the missing opposite edge.** Suppose the common zero set of $s-G(s)$ is not discrete. Its nonisolated locus $X$ is closed, and each point has a nonconstant holomorphic disc through it in $X$. Indeed a nontrivial component equation exists by boundedness on the real plane. Local Weierstrass preparation and the convergent plane-curve parametrization theorem give finitely many branches. The other equation either vanishes identically on a branch or has only an isolated central zero there after shrinking. In particular $X$ is unbounded by the submean inequality for squared norm.

Let $Y$ be all nonzero limits of $s_\ell/r_\ell$ with $s_\ell\in X$ and real $r_\ell\to+\infty$. It is closed off zero by diagonal selection and invariant under positive dilations. Normalize a direction $z$ to unit length and take $R_\ell=|s_\ell|$. In $\Re Q(z)>0$, only edges with $\Re(z\cdot n_j)>0$ can have $L_j(z)\ge0$ by (A). If every $L_j(z)<0$, all contributions give $G(s_\ell)=O(1)$, impossible.

For a unique nonnegative maximizer write $P=z\cdot n$, $T=z\cdot\tau$, and use $p_\ell,t_\ell$ for the projections of $s_\ell$. We have $\Re P>|\Im P|$ since $\Re P^2=\Re Q(z)+2E(T)>0$ and this edge faces forward. Necessarily $|t_\ell|\to\infty$ by the strip estimate and the strict negative exponents of all other edges if $t_\ell$ has a bounded subsequence. Also $\liminf|\Im t_\ell|/|t_\ell|\ge1/\sqrt2$, since a strict shortfall on a subsequence would give $E(t_\ell)\le-c'|t_\ell|^2$, even if $T=0$. Fix a tangent sign with $\Im t_\ell>0$ on a subsequence.

Consider
$$
 p=p_\ell+(1+i\beta)u,\qquad t=t_\ell+v,\quad
 u\ge0,\quad |v|\le2,\qquad N=R_\ell+u.
$$
I claim that for a single $|\beta|<1$ and $\eta>0$, uniformly on these sets for large $\ell$,
$$
 \Re p\ge\eta N,\qquad \Re(p^2)\ge\eta N^2,\qquad
 E(t)-L_j(pn+t\tau)\ge\eta N^2\quad(j\ne\text{winner}). \tag{C}
$$
Start with $\beta=\Re T/\Im T$ if $T\ne0$, otherwise zero. For a nonparallel tangent $dn+f\tau$ the **unpenalized** doubled gap is
$$
 g(u)=2(E(t)-E(dp+ft))=d^2\Re(p^2-t^2)+2df\Re(pt).
$$
The linear coefficient divided by $R_\ell$ tends to $2d^2(\Re P-\beta\Im P)>0$, because $\Re((1+i\beta)T)=0$. The coefficient for $\Re(p^2)$ has the same strict sign. Perturb $\beta$ slightly inside $(-1,1)$ as needed, preserving these inequalities for the finite family. All quadratic coefficients are now positive. In particular $\Re(p^2)\gtrsim N^2$ and $g'(u)\gtrsim R_\ell+u$ uniformly for bounded $v$.

Whenever $\Re p_j\le0$, (A) gives a gap at least $\Re(p^2)/2$. On the interval $\Re p_j>0$ use $g$. If the interval begins at zero with $\Re p_j(0)>0$, the initial gap is $\gtrsim R_\ell^2$ by strict separation of the **continuous** $L_j$ at the limiting direction. If it begins at a crossing $u_*\ge0$, then $\Re p_j(u_*)=0$ and $g(u_*)\ge\Re(p(u_*)^2)\gtrsim(R_\ell+u_*)^2$. Integrating the derivative from either starting point proves (C). There is at most one such interval since $\Re p_j$ is affine in $u$. An opposite parallel edge has $\Re p_j=-\Re p<0$ throughout. This treats the case absent from S without presuming a reflected edge exists.

By (B), (C), and $E_0=E(t)-\Re(p^2)/2$,
$$
 G(pn+t\tau)=O(1)+i\sqrt{2\pi}\,\tau B(t)+o(A(t))
$$
uniformly on the ray and disk. Here $|pn+t\tau|\asymp N$, and the positive margin from $1/\sqrt2$ down to $1/2$ allows every bounded perturbation $v$. Along any sequence of solutions with $\ell\to\infty$, the normal equation forces $N/A\to0$ and then the tangential equation forces $B/A\to0$. The circle bound excludes solutions on $|v|=\rho$ for all $u$ and all large indices of the chosen subsequence.

Fix such an index. The set of $u\ge0$ with a point of $X$ in the open disk contains zero and is relatively closed by compactness of the closed disk and absence of rim points. It is relatively open by projecting a nonconstant local disc to $p$. A constant projection would give an open subset of a complex $t$-line of solutions and hence the entire line, including the rim. The whole ray must therefore be occupied. With this index fixed, $t$ stays bounded, the winning strip is bounded by its original integral estimate, and the others decay by (C). This contradicts $\Re p\to\infty$. This last use of the crude bounds avoids interpreting a little-oh in $\ell$ as a limit in $u$.

**Ties and the cone boundary, S (11).** On any closed ball away from zero in a holomorphic chart, a real part of a holomorphic function cannot take an interior value on $Y$ strictly exceeding all boundary values on $Y$. Otherwise rescale $X$ along a realizing sequence for that point. A boundary gap persists by compactness, since all boundary limits lie in $Y$. Adding a small positive multiple of squared norm preserves the gap but makes an interior maximum impossible on a nonconstant holomorphic disc, including at a singular point. The same argument works for a ball with no boundary points on $Y$.

A nonnegative tie in $\Re Q>0$ uses only forward-facing edges. Their unoriented tangents are distinct, and at most two can attain the same nonnegative value since the angular quadratic form has only a second harmonic and a strictly negative mean $-\Re Q/4$. For a positive tie write $T_j=z\cdot\tau_j$ for the two coordinates. Both are nonzero, and both expansions (B) hold after orienting tangents and passing to a subsequence. The two vectors are independent over $\mathbb C$, so division by the larger $A_j$ (exponentially large in $R_\ell^2$) forces $B_j/A_j\to0$ for that index on a subsequence. Consequently
$$
 \Re((w_k-w_l)T_j)=0,\qquad \Re(T_1^2-T_2^2)=0
$$
for distinct zeros. The displayed holomorphic expressions are coordinates because the other $T$ is nonzero. In the relatively open positive-tie region of $Y$ this produces a finite closed cover, taking the pair to maximize $L_j$ and using one ceiling per oriented frame. A member contains a relatively open piece. After centering and rotating the coordinates this piece lies in $\mathbb R^2$, where $\Re(-z_1^2-z_2^2)$ peaks strictly at zero. This contradicts the boundary-gap property. Zero ties now give the same contradiction, since $\Re T_1^2=\Re T_2^2=0$ describes a finite union of products of real lines. Thus $\Re Q\le0$ on $Y$.

At any $z\in Y$ with $Q(z)=ib$ for real $b$, use coordinates $(w,v)$ with $v=Q-ib$, possible off the origin. The slice $Y\cap\{v=0\}$ is relatively open in that leaf. Otherwise choose a missing $w_0$ near a relative boundary point and a nearest slice point $w_*$ in a closed subdisk, interior by closeness. In a smaller closed coordinate ball around $(w_*,0)$ avoiding the pole, $\Re((w_*-w_0)/(w-w_0))$ is at most one on the slice, with equality only at the center. For $|v|<1/2$, $\Re(v+v^2)$ is strictly negative on $Y$ off the slice. On the boundary first use the strict gap near slice points, then compactness on the remainder to add a sufficiently large positive multiple of $\Re(v+v^2)$. The resulting peak contradicts the boundary-gap property. Relative closedness gives the entire connected component of the punctured leaf.

In coordinates $z_1\pm iz_2$, $Q$ is a product. A nonzero level is connected and positive dilations down from points with one factor $r e^{i\theta}$ and the other $ib/(r e^{i\theta})$ give both punctured null lines in the limit. At level zero one component already gives a punctured null line. Pick any actual edge frame. On either line take $z=e^{i\theta}(n\pm i\tau)$. At zero phase the chosen edge has exponent $1/2$, strictly above every nonparallel edge by the double-angle formula, any opposite edge by (A), and the central exponent zero. In a small interval orient the tangent to have positive imaginary projection. Avoid the finitely many phases of equal leading pole slopes. Equation (B) then gives an exponentially large uncancelled term, contradicting $s_\ell=G(s_\ell)$. Thus $\Re Q<0$ everywhere on $Y$. By compactness on the sphere, $\Re Q(s)\le-c|s|^2$ on $X$ outside a ball. Maximizing $\Re Q$ on $X$ inside a larger ball with a strict boundary gap is impossible by the same disc argument. This proves Claim 1.

### Claim 2. The variational reduction

For $S_0$ in compact $K$, write $q$ for the density of $S_0+Z$. Weak compactness of laws and continuity of output entropy give a maximizer. Indeed densities converge pointwise and are bounded above by a Gaussian tail with $|\log q(y)|\le C_K(1+|y|^2)$ uniformly. Strict concavity of entropy and injectivity of Gaussian convolution by characteristic functions give uniqueness. At the optimum the derivative of entropy toward a point mass at $s$ is
$$
 F(s)=D(N(s,I)\Vert q)-C=|s|^2/2-\mathbb E\log M(s+Z)-C
$$
in nats, by differentiation along mixtures with the same bounds. Thus $F\le0$ on $K$ and its zero average gives equality on the support. Conversely for a candidate law use its own mutual information in place of $C$. Nonpositivity then implies optimality by concavity and integration of the directional derivatives. The same reasoning works in any finite dimension.

On real arguments $\nabla F=s-G(s)$. Since $|\log M(y)|\le C_K(1+|y|)$ for real $y$, the shifted Gaussian kernel against that real logarithm gives an entire extension of $F$ with $Q/2$ for the quadratic term. On the real plane $F\to+\infty$ at infinity. In particular on each nonconstant real polynomial parametrization its composition is entire and nonconstant, hence has finitely many zeros on a compact parameter interval. Constant arcs contribute at most one point each.

Let $P$ be the convex hull of the support. Every real stationary point lies in $\operatorname{relint}P$, because each posterior is equivalent to the prior and hence its expectation, even after averaging, is strictly away from every proper supporting face in the affine span. Every interior equality point is stationary. If $\dim P\le1$, the stationary equality points are therefore confined to a line, where the preceding argument applies. Otherwise, under the finite-boundary-contact hypothesis all support points on $\partial P$ lie on $\partial K$ and are isolated even in the equality set. Accumulation would give stationarity by continuity from interior contacts. Every extreme point belongs to the original compact support by finite convex combination, so $P$ is a polygon satisfying Claim 1. That claim gives finitely many stationary points on the compact constraint, finishing the argument. In particular $K=H[-A,A]^2$ is a parallelogram and the invertible map $x\mapsto Hx$ preserves both the optimization and the cardinality.

### Claim 3. Uniform cardinality

Translate one vertex to zero, pad vertex lists by repetition and pass to any convergent subsequence of such lists in the radius-$D$ ball. Their convex hulls converge in Hausdorff distance to a polygon, segment or point. By weak compactness the maximizing laws have converging subsequences with limits supported in the limiting hull. Any competitor there can be approximated by competitors on the approaching hulls via nearest-point projection. The uniform entropy bounds in Claim 2 and uniqueness therefore identify every subsequential limit with the limiting optimum. The same Gaussian domination implies locally uniform complex convergence of $F$ and its gradient by pointwise convergence of $M$ on the real plane, including convergence of capacities.

The limiting gradient has discrete complex zeros by Claim 1 and the reduction above if the support spans the plane. If the support lies in a line, take orthonormal coordinates along and across that line. The normal gradient is the normal coordinate minus a constant, and the tangential gradient depends only on the first coordinate and is unbounded on the real line. This separability persists over $\mathbb C$ by the shifted kernel. Thus discreteness also holds at all degenerate limits.

Here are details ensuring that multiplicities cannot escape the argument. Around each limiting real critical point choose centered complex coordinates $(z,w)$ so a component $U$ of the gradient is nonzero as a germ on $w=0$. Choose a small $z$-circle and then a small closed $w$-disk such that $U$ is nonzero on the side and the only common zero in the closed bidisk is the center. The perturbed components $U_i,V_i$ retain a fixed number $k$ of $z$-roots of $U_i$ in each fiber by Rouché. The product of $V_i$ over these roots with multiplicity is holomorphic in $w$ and converges uniformly to its limiting counterpart. Indeed the power sums through degree $k$ are contour integrals of $V_i^j\partial_z U_i/U_i$ divided by $2\pi i$, and Newton's identities give the product. The limiting product has no zero away from $w=0$. Rouché bounds the number of vanishing fibers by its order there, each contributing at most $k$ distinct points. The finitely many limiting critical points in the real radius-$D$ ball have such neighborhoods, and compactness excludes any others in the remainder for large $i$.

For boundary contacts pass also to convergent subsequences of starting vertices and **unit** directions of each edge, taking a fixed number of edges along the subsequence. Restrictions of $F_i$ to these lines converge locally uniformly to nonconstant entire functions, even when edge lengths tend to zero. A circle enclosing the real parameter interval $[0,D]$ and avoiding limiting zeros gives a uniform Rouché bound for each edge. These arguments contradict any divergent sequence of contact counts, proving existence of $N(D,m)$.

For $D>0$, take regular $m$-gons of circumradius $0<r<\min(1,D/2)$. The Hessian of $F$ on the real plane is identity minus the expected posterior covariance, hence at least $(1-r^2)I$ since each unit projection has second moment at most $r^2$. Strict convexity forces contacts to be vertices and rotational invariance of the unique optimizer puts mass on every vertex. Thus $N(D,m)\ge m$ for $m\ge3$.

### Claim 4. Binary threshold and the complex logarithm

For the binary law the real divergence up to an additive constant is $|s|^2/2-J_a(s_1)$. At fixed $u=s_1^2\in[0,a^2]$ its maximum in the ellipsoid is, up to the same constant,
$$
 \tfrac12(u+b^2(1-u/a^2))-J_a(\sqrt u).
$$
This function is strictly convex in $u$. Indeed $J_a''(x)=a^2\mathbb E\operatorname{sech}^2(a(x+Z_1))$ is strictly decreasing for $x>0$, by writing the even decreasing integrand as an integral of indicators of centered intervals. The Gaussian probability of each nontrivial such interval decreases strictly under positive translations. Hence $J_a'(x)/x$ is strictly decreasing as an average of $J_a''$ on $[0,x]$. The maximum in $u$ is attained at an endpoint. The two atoms have equal divergence, so Claim 2's variational criterion says exactly that the endpoint $a^2$ dominates or ties zero.

The right side of Claim 4 is DBK (15) after inserting the binary output density and canceling its normalization. Equality really occurs. For $0<a<1$,
$$
 0<(1-a^2)a^2/2\le a^2/2-J_a(a)+J_a(0)<a^2/2
$$
by $0<J_a''\le a^2$. Choose $b$ by equality. The two unused minor-axis contacts in the ellipse are compatible with the unique binary optimum. In particular the explicit choice $a=1/2,b=1/4$ satisfies the criterion strictly and lies within the small-ellipse regime.

For that explicit choice the quadratic tilt in DBK Definition 2 and Lemma 4 leaves the binary weights unchanged. Their function (36) is $J=J_{1/2}$, independent of the second coordinate. Its true entire continuation is the shifted Gaussian kernel integral. It is even, and integration by parts on the real line gives
$$
 J'(z)=\frac1{\sqrt{2\pi}}\int_\mathbb R e^{-(y-z)^2/2}\,\tfrac12\tanh(y/2)\,dy .
$$
Let $U=2\pi k$, $k$ a positive integer. Shift this contour to height $U$ at $z=ix$. The hyperbolic factor is periodic under $iU$ and has simple poles of residue one at $i(2j+1)\pi$, $0\le j<k$, between the lines. Vertical sides decay for fixed $k,x$. Thus
$$
 J'(ix)=J'(i(x-U))+i\sqrt{2\pi}
 \sum_{j=0}^{k-1}e^{(x-(2j+1)\pi)^2/2}.
$$
Integrate after multiplying by $i$ over $0\le x\le U$ and use evenness to obtain
$$
 J(iU)-J(0)=-\frac{\sqrt{2\pi}}2
 \sum_{j=0}^{k-1}\int_0^U e^{(x-(2j+1)\pi)^2/2}\,dx . \tag{D}
$$
This grows faster in magnitude than any polynomial by the first term on $[U-1,U]$. Already at $k=1$, $J(0)\le1/8$ by $\log\cosh t\le t^2/2$, and the magnitude of the decrement is at least $\sqrt{2\pi}\,\pi(1+\pi^2/6)$ using $e^t\ge1+t$. Hence $|J(2\pi i)|>14$, while the right side of DBK (42) is
$$
 1/8+1/32+\sqrt{1+16\pi^2}/16+2\pi<8.
$$
In (40) **every** pointwise branch of the logarithm at this shift has real part $\log\cosh(Z_1/2)$ because $\cosh(Z_1/2+i\pi)=-\cosh(Z_1/2)$. Its expectation cannot equal the continuation. The existence assertion for an entire extension is fine. Its identification inside the logarithm and the subsequent growth estimate fail. This example has two atoms and gives no counterexample to DBK Theorem 3 itself.

## Verification

I read the catalog entry and all four earlier attempts. The entry has `lean_status: pending`. A search in `lean/InfoTheory/Problems/` found only the separate scalar support module for this topic. I checked the mathematical scope directly against the problem text. There is no formal verification or claim of a checked Lean solution.

From the repository root set `p=attempts/amplitude-constrained-mimo-awgn`. I reran the following checks.

- `python3 -B "$p/code/strip_width.py"` returned 999716 and 999804 in upper millionths, a finite check of the earlier scalar convolution.
- `python3 -B "$p/code/box_residues.py"` with mpmath 1.3.0 reproduced all six cases. The largest observed residual was approximately $1.34\cdot10^{-56}$. The printed Python block of the Gemini attempt reproduced the reported width roots and three Hankel ratios. That block does not implement the reported rhombus optimization and does not certify the final digits of the width roots.
- `python3 -B "$p/code/verify_mimo_audit.py"` uses only the standard library. Its exact arithmetic checks 14,850 base-point and competitor combinations in (C), including 1,100 crossings counting $u_*=0$. It uses $1\le x\le5$, $|y|\le4$, $|a|\le b\le6$ integral for $P=x+iy,T=a+ib$, with $\Re Q>0$, the signed permutations of the legs of the triples $(3,4,5),(5,12,13),(8,15,17)$ and the perpendicular directions. It perturbs endpoint slopes by a factor $999/1000$ and skips initially active competitors lacking strict separation.
- The same [independent verifier](code/verify_mimo_audit.py) tests the nonsymmetric triangular hull with $M\propto e^z\cosh^2 w+1$, a positive finite signal law after removing the Gaussian tilt. It integrates on 256 equally spaced points of $|w-i\pi/2|=1/|t|$ with $z=(1+0.4i)r,t=(0.2+0.65i)r$, dividing out the central Gaussian and $2\pi i$. The discrepancies from the predicted normal and tangential pair $(0,2)$ were approximately $2.78\cdot10^{-4},8.33\cdot10^{-9},1.21\cdot10^{-13}$ at $r=12,24,36$. The final check uses rational inequalities for the $14$ and $8$ bounds, then compares the direct real convolution on $[-14,14]$ with (D) at $U=2\pi$, with 1024 and 2048 steps per half-interval and Simpson quadrature for the residue integral. Both give approximately $-128.55544$. All quadrature here is floating-point regression only. No finite test proves the complex-curve or asymptotic arguments.

## Dead Ends

Ranking all tangents by $E$ regardless of orientation fails for a polygon with a missing opposite side. A formally winning strip can be entirely behind the saddle. Penalizing the normal half-line and restarting the separation estimate when a competitor turns forward fixes that defect. A pointwise lower bound on the residue sum still fails because of phase cancellation, as the old script illustrates. The circle and open-projection argument remains necessary in this proof.

For ellipses the pointwise complex logarithm route fails by (D). A curved boundary can itself be an entire contact component, as on a small disk. Claim 2 reduces the ellipse problem to excluding infinitely many boundary contacts, but the present audit does not do that in general. Higher-dimensional discreteness, effective bounds for wide oblique boxes and a closed capacity formula also remain outside this result.

## Novelty Check

I searched web and arXiv-indexed results for Gaussian MIMO with “per antenna”, “amplitude constrained”, “box”, “parallelogram”, “polygon”, “polytope”, “finite support”, “analytic curves”, “optical”, “2026”, and for the ellipse paper with “two-point”, “erratum”, “correction”, “Lemma 5” and its arXiv identifier. The primary sources inspected are listed below. The general 2019 conclusion allows null curves. The 2024 theorem treats a different constraint and a small-radius regime. I found no external result establishing finite support for arbitrary planar polygons, the uniform cardinality assertion or the specific analytic correction. This is a search result, not a priority guarantee. The centrally symmetric proof, especially its gradient residues, fixed circle and limiting-curve argument, is due to S within the prior attempts. My extensions use (A) and (C), the compactness argument of Claim 3 and the explicit contour identity (D).

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** for an unverified major-update draft under the requested pending-Lean workflow. This is a research recommendation only. Formal validation still requires the missing statement, kernel proofs and independent replay and review.

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | The analytic proof survives this audit, including the nonuniform direction and split-pole tests. No kernel verification. |
| Novelty | 5/5 | The combined polygon result excludes arbitrary stationary curves by controlling the complex gradient. No equivalent proof surfaced in the sources checked. |
| Significance | 5/5 | Resolves the all-amplitude, all-invertible planar box question if correct, with a uniform extension to degenerating polygons. |
| Exposition | 4/5 | The proof separates contour estimates from complex-curve propagation. A manuscript should separate the ellipse correction from its main line. |

### Strongest Case for Rejection

The argument has several coupled limits. A missed pole uniformity condition or an unjustified maximum principle on a possibly singular limiting set could invalidate the sole mechanism excluding transcendental components. The proof above uses shrinking circles, a uniform gap on the infinite ray and a boundary-gap argument on rescalings to address these risks. The cardinality bound gives no computable constellation size, and the ellipse correction does not settle general ellipses. The full-paper case rests on the planar finiteness theorem, not those ancillary observations.

## References

- [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), strip criterion and holomorphic product technique for nearby channels.
- [2026-12-12-gemini.md](2026-12-12-gemini.md), polygonal support hull and deformation. Its logarithmic slit extraction is unnecessary here.
- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), width $4.44$ and separate large-amplitude estimates. The latter are not premises of this proof.
- [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md), Claims 1–2 and (1)–(11), audited above.
- A. Dytso, M. Goldenbaum, H. V. Poor and S. Shamai (Shitz), [Entropy, vol. 21, no. 2, art. 200, 2019](https://www.mdpi.com/1099-4300/21/2/200), publisher HTML, §3 Theorem 3 and Remark 4. The support is nowhere dense and Lebesgue null, with spherical examples demonstrating the distinction from finiteness.
- A. Dytso, L. Barletta and G. Kramer, [ISIT 2024 conference text, Politecnico di Milano copy](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf), [proceedings metadata, pp. 2365–2370, DOI 10.1109/ISIT57864.2024.10619699](https://portal.fis.tum.de/en/publications/on-22-mimo-gaussian-channels-with-a-small-discrete-time-peak-powe/). Checked Theorems 2–3, (15), (33)–(34), §III-B Lemmas 4–6 and (36)–(46), also the [extended arXiv:2401.17084v1](https://arxiv.org/pdf/2401.17084), 30 January 2024, including Appendices D–E. The printed Theorem 3 uses $0\le r_m\le r_p<\sqrt2$, with strict upper endpoint despite the abstract's inclusive wording. The analysis here addresses the text of those versions.
