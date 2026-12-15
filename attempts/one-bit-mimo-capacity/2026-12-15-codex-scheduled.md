---
problem: one-bit-mimo-capacity
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Five input symbols can be necessary with only four possible output patterns. At power 3 one invertible real two-by-two channel has a unique five-symbol optimum, while another has exactly two smallest optima, both asymmetric, and needs six symbols under central symmetry. For every $n\ge2$ the sharp worst-case minimum sizes with $n$ one-bit receivers are $2^n+1$ unrestricted and $2^n+2$ symmetric, already on open sets of invertible square channels.

## Approach

The [compact dual and support test](2026-12-12-codex-new-r1-f.md) already address the problem's finite-dimensional criterion for all matrices. I tried to count the contacts directly, starting from the [equal-norm classification](2026-12-14-codex-scheduled.md). With unequal proportional rows, two **different positive radii** can tie zero. The tie persists at full rank and can also take the form of three nonzero pairs. This makes the linear equations for the weights decisive. A product construction then forces a separate copy of the two-row equations conditional on each added input sign pattern.

## Claims

1. **[proved]** For the three channels below the indicated intervals are maximal affine segments of capacity in power. The equations below give every optimizer there. In Cases 1 and 2 the unique optimum has five symbols throughout the interior. In Case 3 every interior power requires six symbols under central symmetry. Without symmetry the minimum is five except at one interior power where it drops to four. The finite inequalities in this claim are proved by the [integer interval certificate](code/scheduled_support.py).
2. **[proved]** The diagrams on these segments persist under small matrix perturbations. Just outside either endpoint capacity is analytic with strictly negative curvature up to that endpoint. It is continuously differentiable but not twice differentiable at the endpoints. The adjacent optimum is unique, with four symbols on the left and either three (Cases 1–2) or four (Case 3) on the right.
3. **[proved]** For $n\ge2$ and any number of transmit dimensions, $2^n+1$ symbols suffice and $2^n+2$ suffice with central symmetry. Both bounds are simultaneously sharp on a nonempty open set of invertible $n\times n$ channels and powers, even at any prescribed positive power after scaling the channel.

## Details

### A common supporting line

Use nats, $L=\log 2$, $m(u)=2\Phi(u)-1$ for the standard normal cdf, and $D(r)=L-h((1+r)/2)$ for binary entropy $h$. Put $f=D\circ m$. At input $X=(x,y)$ write
$$
(u,v)=HX,\qquad M=(m(u),m(v)),\qquad q=m(u)m(v),\qquad
p=x^2+y^2,\qquad G=f(u)+f(v).
$$
The channel signs are independent given $X$. Their product has mean $E q$. The joint output entropy is at most $2L-D(E q)$ by conditioning on that product, with equality exactly when both sign means vanish. For any $b$ and $\lambda>0$ put
$$
F=G-bq-\lambda p,\qquad h_*=\max_X F(X),\qquad r=\tanh b.
$$
Then
$$
I\le E G-D(E q)\le h_*+\log\cosh b+\lambda P.
$$
Equality holds exactly for laws supported on the maximizers with $E M=0$, $E q=r$, $E p=P$. Indeed $D$ has derivative $\operatorname{atanh}$ and $D(r)=br-\log\cosh b$. These conditions include nonsymmetric laws.

### Case data and exact specification for Claim 1

Use $H=\left(\begin{smallmatrix}1&0\\a&d\end{smallmatrix}\right)$. The following list gives the left and right endpoints $P_-,P_+$ to within $10^{-9}$ and the capacity at power 3 in **bits** to within $10^{-12}$.

- Case 1 has $(a,d)=(2,0)$, endpoints $(2.659800689,3.266676384)$ and rate $1.010925548692$.
- Case 2 has $(a,d)=(2,0.05)$, endpoints $(2.747301095,3.314503937)$ and rate $1.010997197132$.
- Case 3 has $(a,d)=(1.975,0.113)$, endpoints $(2.896401454,3.153309530)$ and rate $1.010611719368$.

Define $X_1,X_2,X_3,b,\lambda$ by the eight equations
$$
\nabla F(X_i)=0\quad (1\le i\le3),\qquad
F(X_1)=F(X_3)=F(X_2).
$$
Take the unique root in the closed box of radius $10^{-10}$ in each coordinate about the corresponding row of `CASES` in the checker, in the order just given. The root lies within $10^{-12}$ of that row. For readability, here are the centers rounded to six places.

```text
       X1                     X2                     X3                     b         lambda
1  (1.116371,0)          (1.901599,0)          (0,0)                  1.261800   0.018316
2  (1.071238,0.126876)   (1.917340,0.002567)   (0,0)                  1.262458   0.018146
3  (0.860965,0.423451)   (1.868634,0.008842)   (0.294307,0.431392)   1.259508   0.018869
```

The checker proves that the maximizers are exactly $\{\pm X_i\}$ and the Hessian is negative definite at each. In the first two cases $X_3=0$ exactly since replacing it by its negative preserves the box and equations. Case 1 also describes a scalar transmitter with gains 1 and 2, since wasting power in the second coordinate strictly lowers $F$. In Case 3 all three representatives map to the same open receive orthant.

Write $p_i,q_i,M_i$ for the values at $X_i$. Define the total masses $w_i=w_i(P)$ of the three reflection orbits by
$$
\sum w_i=1,\qquad \sum p_iw_i=P,\qquad \sum q_iw_i=r .
$$
The three-by-three weight matrix is invertible. The checker gives $p_3<p_1<p_2$, $q_3<q_1<r<q_2$ and slopes of signs $(-,+,+)$. The roots of $w_3$ and $w_1$ are $P_-$ and $P_+$ respectively, and $w_2(P_-)>0$. Hence precisely the stated closed interval is feasible. At power 3 the masses to within $10^{-9}$ are

```text
1   0.177320099   0.768514669   0.054165232
2   0.204993844   0.751172403   0.043833754
3   0.138196779   0.819392989   0.042410233
```

Splitting each pair equally attains capacity
$$
C(P)=A+\lambda P,\qquad A=F(X_3)+b-\log(1+r).
$$
The intercepts in order are $0.645771378457$, $0.646332157471$, $0.643895010842$ within $10^{-12}$. Outside the interval this line is strict by the equality conditions and attainment (tightness of the power ball, lower semicontinuity of power, bounded continuous channel probabilities and conditional entropy). This proves maximality.

For a nonzero pair put masses $(w_i\pm t_i)/2$ at $\pm X_i$. A singleton zero has mass $w_i$ and $t_i=0$. The remaining conditions are $\sum_i t_i M_i=0$ and $|t_i|\le w_i$. In Cases 1 and 2 the first two vectors are independent, forcing all imbalances to vanish. In Case 3 all two-column minors are nonzero. Let $N$ be the vector of signed cofactors (cross product of the two rows of the matrix with columns $M_i$). Exactly the imbalances
$$
t=\tau N,\qquad |\tau|\le\min_i w_i/|N_i|
$$
are possible. The second ratio exceeds both others at both endpoints and therefore throughout. The first and third ratios cross once at $P_c=3.082630573$ within $10^{-9}$. In the interior, saturating the bound removes one symbol, or two at $P_c$, and these are the only two smallest laws. At either endpoint only two pairs are used and the optimum is unique. Thus even the minimum support size can have an isolated downward jump inside an affine interval.

### How the finite proof works

All bounds in this section are implemented in `scheduled_support.py`. The search for centers used floating-point roots only to select the displayed rational data. No approximate equality test enters the proof.

**Root isolation.** Write $U$ for the eight residuals and $z_0$ for a center. Interval elimination proves every matrix in the entrywise Jacobian enclosure on the box is invertible, by pivots avoiding zero. It also encloses $-J^{-1}U(z_0)$ strictly inside the displacement box simultaneously for all such matrices $J$. Take $J(z)$ to be the integral average of the Jacobian on the segment from $z_0$ to $z$. The continuous self-map $z\mapsto z_0-J(z)^{-1}U(z_0)$ has a fixed point by Brouwer, hence a root. Two roots would contradict invertibility of the average Jacobian on their joining segment. The displacement enclosure thus also refines the box. The same elimination routine solves for the orbit masses and slopes.

**Global exclusion.** Reflection allows $x\ge0$. The checks $2L+b<169\lambda$, $3a-13d\ge3$ and $2L-bm(3)^2<9\lambda$ imply that outside $[0,3]\times[-13,13]$ one has $F<0$. Indeed for $|y|\le13$ and $x\ge3$ both margins are at least 3. The candidate height is nonnegative. Inside the rectangle a global maximizer must still be stationary with negative semidefinite Hessian, including at $x=0$, since the original problem is unconstrained.

For $e=m'$ and $J=\operatorname{atanh}m$, the receive-coordinate derivatives of $B=G-bq$ are
$$
B_u=e(u)(J(u)-b m(v)),\qquad B_{uu}=e(u)^2/(1-m(u)^2)-uB_u,
\qquad B_{uv}=-b e(u)e(v)
$$
and their interchanges. The code pulls these back through $H$ and subtracts the quadratic cost. On each rectangle it tests height, gradient and Hessian, both directly and with centered Taylor bounds. For midpoint gradient $g$ and possible displacement $s$ to a stationary point one needs $g+Ds=0$ for some average Hessian $D$ in the interval enclosure. Multiplication by the adjugate gives the additional test $\det(D)s+\operatorname{adj}(D)g=0$. If the Hessian is strictly negative definite throughout the rectangle enlarged to include a certified contact, strict concavity allows only that stationary point. Remaining rectangles are bisected with both children closed. This exhausts the domain with respectively 308, 209 and 974 terminal rectangles.

**Arithmetic.** Endpoints are integers in units of $10^{-55}$ with outward rounding. Machin's formula and alternating arctangent bounds give $\sqrt{2/\pi}$ using integer square roots. At nonnegative arguments through 8 the density factor and its integral use the exponential series through index 199 with an alternating tail bounded by term 200, also after integration. Negative arguments use parity. Logs use powers of two and $2\operatorname{atanh}z$ through degree 121 with $0\le z\le1/3$ and tail bounded by $3/3^{123}$. Endpoint evaluation uses monotonicity of $m,J$, and of $e,f$ on either half-line. The exponential for $r$ uses a positive series through index 80 and a geometric tail bound. The checks include the power and rate brackets, nonvanishing minors, signs and ratio comparisons used above.

### Claim 2. Stability and neighboring powers

The nonsingular eight-equation Jacobian continues the three contacts and both dual parameters analytically in the entries of $H$. The origin, when present, stays fixed by symmetry. Strict local concavity persists. Uniform coercivity ($\lambda$ bounded below) and the strict gap off small neighborhoods of all contacts on a large compact disk preclude new maximizers. All strict inequalities used in the weight calculation persist, including the endpoint comparisons in Case 3. The endpoints and the interior crossing therefore move analytically.

For a fixed such channel, take powers tending to either endpoint. Optimal laws are tight and every weak limit is optimal there by continuity of capacity in positive power (concavity) and the same semicontinuity argument as above. The endpoint law is unique. By the [two-row supporting-line argument](2026-12-12-codex-new-r1-f.md), every nearby symmetric optimum is supported on maximizers of its own $F$ with $b=\operatorname{atanh} E q$ and price a supergradient of capacity. To see convergence of prices directly, any supergradient at the endpoint must give stationarity at the same nonzero contact with the same $b$ by first variation against an antipodal pair. Thus it equals $\lambda$, and secant bounds give convergence of neighboring prices. The output also converges. In particular the prices stay positive, power is exhausted, and uniform coercivity and local strict concavity leave at most one orbit near each old orbit. Both positive endpoint masses must persist.

If all three orbits were used just outside, they would again solve the eight equations locally, hence would reproduce the original supporting line, impossible. Thus precisely the two endpoint orbits are used. This argument also covers nonsymmetric laws by reflection averaging, which preserves the orbit masses. Their within-pair weights are forced by independence of the two mean vectors, or by a single nonzero vector when one orbit is zero.

For clarity, parametrize these two orbits by their nonzero representatives and one free weight, fixing a zero orbit at zero. Let $V=\sum w_iG_i-D(\sum w_i q_i)$ and $B=\sum w_i p_i$ on these parameters. At the endpoint the Hessian $T$ of $V-\lambda B$ has quadratic form
$$
\sum_i w_i\,\delta X_i^\top F''(X_i)\delta X_i
-D''(r)\left(\delta\sum_i w_i q_i\right)^2 .
$$
The mixed terms from varying weights cancel by stationarity. The first term controls all free positions and the second controls any pure weight change because the two $q_i$ differ. Thus $T$ is negative definite. Also $\nabla B\ne0$ by the distinct costs. The bordered stationarity system for $B=P$ is invertible, giving one analytic branch. All neighboring exterior optima lie on it by the localization above. Its rate derivative is the multiplier and its second derivative at the endpoint is
$$
(\nabla B^\top T^{-1}\nabla B)^{-1}<0
$$
by differentiation. This proves the asserted mismatch with zero curvature on the affine side. In particular the five-symbol interval in Case 2 ends by **losing two symbols** as power increases, despite the eventual four-symbol theorem of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md).

### Claim 3. Sharpness for every output dimension

**Upper bounds.** Write $K=2^n$. Attainment follows as above. For a law attaining capacity take the vector of the first $K-1$ output probabilities given the input, conditional entropy and power. Its mean is in the convex hull of its range. Indeed it lies in the closed convex hull by separation, and any supporting hyperplane through a relative boundary mean contains the random vector almost surely. Restrict to that hyperplane and iterate in lower dimension. A relative interior point is in the convex hull by approximating the vertices of a small enclosing simplex in the affine hull. Thus a finite mixture reproduces the mean. Among these finitely many points minimize mean conditional entropy preserving output, mass and mean power. An extreme solution uses at most $K+1$ points by the number of constraints, and must still be optimal. For symmetry first reflect and average, then apply the same argument to uniform input orbits and the $K/2$ output reflection classes. The output is uniform within each class. At most $K/2+1$ orbits suffice. This gives the claimed $K+2$ symbols. Here symmetry means invariance under simultaneous negation of the whole input vector.

**Lower bounds.** For $n=2$ use Case 3 at power 3. For $n>2$ start instead with Case 2, whose left endpoint uses four symbols, whose interior uses five and whose right endpoint uses three. Write $k=n-2$, $m_0=2^k$, $\Delta=P_+-P_-$. Append $k$ independent scalar channels to the matrix by taking the block diagonal sum with $gI_k$. Use
$$
g^2=2\lambda/f'(1),\qquad s=1/g^2,\qquad
P_{\rm total}=ks+P_-+\eta,\qquad 0<\eta<\Delta/m_0.
$$
Each scalar input $Z$ has information at most $E f(gZ)$, with equality exactly for a uniform sign output. The function $t\mapsto f(g\sqrt t)$ is strictly concave on $[0,\infty)$ by the integral proof in [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), and its derivative at $s$ is $\lambda$. Hence the tangent at $s$ gives a common price with equality only at $Z=\pm\sqrt s$ equiprobably.

By subadditivity of output entropy and conditional independence, joint information is at most the sum of the block marginal informations. Summing the supporting lines now gives the exact capacity
$$
A+\lambda(P_-+\eta)+k f(1).
$$
Independent optimal inputs at those budgets attain it. Every optimum therefore exhausts power, uses only the certified first-block contacts and scalar pairs, and has independent block outputs with the same prescribed marginals. Independence of the **inputs** is not assumed.

Let $U$ be the added $k$ input signs. The transition matrix from $U$ to the last $k$ outputs is a tensor power of the symmetric two-by-two stochastic matrix with eigenvalues $1,m(1)$. It is invertible and preserves uniformity, so $U$ is uniform. Applying the inverse separately at each first-block output shows that the first-block output has its prescribed distribution even conditional on each $U=u$. Indeed the last outputs depend only on $U$ and fresh independent noises.

Conditional on $u$, the first-block law thus has $E M=0$, $E q=r$ and only the Case 2 contacts. With conditional power $P_u$ the weight calculation forces $P_u\in[P_-,P_+]$ and the unique law there. Conversely these laws with mean power $P_-+\eta$ achieve equality. Since
$$
\sum_u (P_u-P_-)=m_0\eta\in(0,\Delta),
$$
no pattern reaches the right endpoint and at least one is interior. Distinct patterns give disjoint input sets, hence at least $4m_0+1=K+1$ symbols. Under central symmetry $P_u=P_{-u}$, requiring at least two interior patterns and $K+2$ symbols. Concentrating the surplus on one pattern or equally on one opposite pair realizes both minima.

**Open sets.** The minimum size is lower semicontinuous at each example. Otherwise take a weak limit along a subsequence of smaller optimal laws, using bounded powers. Having at most a given finite number of atoms is closed under weak limits of such laws (test disjoint open neighborhoods of putative support points), as is central symmetry. Information converges since the channel functions are bounded and converge uniformly on compact sets. The limit is feasible by lower semicontinuity and optimal by testing a scaled version of a fixed limiting optimizer at each nearby budget. This contradicts minimality. The universal upper bounds now give simultaneous sharpness on a neighborhood. Scaling $H$ by a positive constant and powers by its inverse square preserves support sizes, proving the prescribed-power assertion.

## Verification

Run from the repository root with Python 3.9 or later.

```text
python3 -B attempts/one-bit-mimo-capacity/code/scheduled_support.py
python3 -B attempts/one-bit-mimo-capacity/code/scheduled_phases.py
python3 -B attempts/one-bit-mimo-capacity/code/four_points.py
```

All passed locally. The first is the finite proof for Claim 1. The other two rerun the earlier checks. The analytic arguments have no independent review or formal verification. The problem is marked `lean_status: pending` and has no paired frozen Lean statement in this revision.

## Dead ends

For $s=x^2$ in Case 1 I tried to transplant the equal-gain curvature argument to $G(s)-bq(s)-\lambda s$. A strictly increasing $G''/q''$ with $q''<0$ would allow at most one positive maximizing radius, by the convex-then-concave shape. The certified double positive tie rules this out. Similarly an argument assigning at most one point to each open receive orthant fails even at full rank. The exact support diagram for arbitrary unequal rows and powers beyond the general optimization remains open here. The sharp bounds concern the **smallest** optimal support, without bounding all possible optimal supports by that size.

## References

- Prior attempts consulted were [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), [2026-12-13-gemini-4-neon-audit.md](2026-12-13-gemini-4-neon-audit.md) and [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md). The first gives the five-point and three-orbit upper bounds for two rows. The last proves at most four symbols in its equal-norm and perturbative regimes. The contribution here is necessity, including the penalty for symmetry and its extension in dimension.
- J. Singh, O. Dabeer and U. Madhow, [On the Limits of Communication with Low-Precision Analog-to-Digital Conversion at the Receiver](https://wcsl.ece.ucsb.edu/sites/default/files/publications/jassi_jouradc.pdf), Proposition 2, Theorem 1 and conclusion. Their $K+1$ bound and question about $K$ symbols concern a scalar observation with a $K$-bin quantizer. Even Case 1 uses **two independently noisy observations**. This leaves their scalar quantizer question separate.
- J. Mo and R. W. Heath Jr., [Capacity Analysis of One-Bit Quantized MIMO Systems with Transmitter Channel State Information](https://arxiv.org/pdf/1410.7353), author version, Propositions 2–3 and discussion of zero signaling. Those high-SNR results concern a complex model. The present examples certify several contacts per orthant at finite power in the real model.
- Searches included one-bit SIMO unequal gains and optimal constellations, one-bit MIMO mass points and sharp cardinality, and quantized Gaussian channels with $K$ versus $K+1$ inputs, including 2025–26 results. I did not find these sharpness examples or the all-dimension necessity argument in the sources checked. No priority claim.
