---
problem: one-bit-mimo-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For two real one-bit receivers with equal nonzero row norms, the capacity-achieving law is unique at every power. For independent nonorthogonal rows, a critical absolute row correlation of approximately $0.85357763945$ separates two cases. At or below the threshold the support jumps directly from two symbols to four as power increases. Above it a three-symbol interval intervenes. The optimal symbols lie on the sum and difference directions. I also prove persistence of the support diagram for small row imbalance away from the orthogonal and singular endpoints, and compute the local displacement of its critical point.

## Approach

The [all-matrix dual](2026-12-12-codex-new-r1-f.md) already gives a finite-dimensional characterization in the sense of the problem. I tried to count and locate its contacts for every matrix. For equal row norms there are two ways to replace an off-axis input by a mixture on the two axes. One preserves mean squared receive amplitude and the other preserves conditional entropy. They handle opposite signs of the interaction. A Gaussian square probability then controls how many radii can occur on each axis.

## Claims

1. **[proved]** For equal nonzero row norms, the formulas below give the unique optimal law and capacity at every positive power, including both rank-one and orthogonal cases. For independent nonorthogonal rows there is exactly one transition $2\to4$ if $1<K\le K_*$, and exactly two transitions $2\to3\to4$ if $K>K_*$. Here $K$ is the squared singular value ratio and $12.6591159470<K_*<12.6591159471$.
2. **[proved]** In the normalized coordinates below, on any compact interval of $1<K<\infty$, for all sufficiently small $|\epsilon|$ the same support counts, order and uniqueness hold with an even analytic threshold $K_*(\epsilon)=K_*+k_2\epsilon^2+O(\epsilon^4)$, where $3.57457<k_2<3.57459$. The signal directions can rotate. The neighborhood size is not quantified.

## Details

### Coordinates and optimality conditions

Use nats. Flip an output sign to make the row inner product nonnegative. Write $(u,v)=Hx$, $z=(u+v)/2$, $w=(u-v)/2$. For invertible $H$, divide the transmit power by $\alpha=\|H^{-1}(1,1)^\top\|^2$. The resulting cost and budget are
$$
c=z^2+2\epsilon zw+Kw^2,\qquad p=P/\alpha .
$$
Thus $K=\|H^{-1}(1,-1)^\top\|^2/\alpha\ge1$ and $\epsilon$ is the inner product of these two inverse images divided by $\alpha$. Equal row norms $g$ mean $\epsilon=0$, $K=(1+\rho)/(1-\rho)$ and $p=Pg^2(1+\rho)/2$, where $\rho$ is the absolute normalized inner product. For identical rows use only $w=0$, $p=Pg^2$, and minimum-norm preimages. Denote this case by $K=\infty$.

Put $m(t)=2\Phi(t)-1$, $D(r)=\log 2-h((1+r)/2)$ for binary entropy $h$, $f=D\circ m$, and
$$
G=f(u)+f(v),\qquad Q=m(u)m(v),\qquad
A(s)=2f(\sqrt s),\qquad q(s)=m(\sqrt s)^2,\qquad C_0=2/\pi.
$$
By Claim 1 and the duality argument in [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), every optimum uses all power, has zero sign means and common $r=E Q\ge0$, and is supported on the global maxima of
$$
F=G-bQ-\lambda c,\qquad b=\operatorname{atanh}r,\quad \lambda>0 .
$$
Here $\lambda$ is the price per normalized power. These conditions suffice by the tangent inequality for $D$. Capacity is $E G-D(r)$. In particular a law on antipodal pairs with equal within-pair masses has rate given by this formula. The cited proof uses reflection, a supporting line in power and first variation in the input law.

### Two Gaussian curvature facts

For $s\ge0$ let $d=-q''/q'$, $a=-A''/A'$, $T=A'/q'$ and $R=A''/q''$. We will use
$$
1/2\le d\le 2/3,\qquad 1-C_0\le a\le 1/2,\qquad
R(0)=1-1/\pi,\quad R'>0,\quad R(\infty)=\infty .
$$
Indeed with $e=m'$, $J=\operatorname{atanh}m$, $j(s)=\int_0^1\exp(-sy^2/2)\,dy$,
$$
q'=C_0 e^{-s/2} j(s),\quad
A'=e(\sqrt s)\int_0^1 J'(y\sqrt s)\,dy,\quad
T=J(\sqrt s)/m(\sqrt s).
$$
The continuous values at zero are understood. Thus $d=1/2-(\log j)'$ decreases, since $(\log j)''$ is a variance.

For independent standard normals $Z_i$, $1-q(s)=\Pr(\max Z_i^2>s)$ with two coordinates. Conditioning on the uniform polar angle expresses this as $E e^{-sV}$ with $V=1/(2\max(\cos^2\theta,\sin^2\theta))\in[1/2,1]$. Consequently
$$
(\log J'(\sqrt s))'=-1/2-(\log(1-q))'=:l(s)
$$
decreases from $C_0-1/2=:L_0$ and stays nonnegative. In the integral for $A'$ weight $y$ proportionally to $J'(y\sqrt s)$ and put $X=y^2 l(sy^2)$. Then $a=1/2-E X$ and
$$
a'=-E[y^4 l'(sy^2)]-\operatorname{Var}(X)\ge -L_0 E X.
$$
Since $R=T a/d$,
$$
(\log R)'=d-a+a'/a-d'/d\ge d-1/2+(1-L_0/a)E X>0 .
$$
Here $d>1/2$ at finite $s$ and $1-C_0>L_0$. The endpoints follow by $E X=L_0/3$ at zero and $T\to\infty$.

Also $\log j$ is strictly concave **as a function of $A$**. For the probability density proportional to $\exp(-sy^2/2)$ on $[0,1]$ write $U=y^2/2$. Then
$$
\frac{(\log j)''}{-(\log j)'}=\frac{\operatorname{Var}U}{E U}
\le \frac{E U^2}{E U}\le 3/10<a .
$$
The last ratio is the mean under the size-biased density, decreasing by the same variance identity from its value at zero. This gives the asserted sign by twice differentiating with respect to $A$.

### Reduction to two axes when $\epsilon=0$

Set $x_1=u^2,x_2=v^2$, $S=(x_1+x_2)/2$. Write $c=(1+K)S/2-(K-1)uv/2$. The positive and negative product axes refer to $w=0$ and $z=0$ respectively. At squared margin $s$ their $(G,Q,c)$ triples are $(A(s),q(s),s)$ and $(A(s),-q(s),Ks)$.

Suppose $x_1\ne x_2$. For $uv\ge0$, mix the two axes at $S$ with mean relative sign $uv/S$. This preserves cost and strictly increases $G$ by strict concavity of $A$. It weakly decreases $Q$, since $Q=C_0 uv j(x_1)j(x_2)$ and $\log j$ is convex in $s$. Hence it improves $F$.

For $uv<0$ take $A(s)=(A(x_1)+A(x_2))/2$, so $s<S$. Then $|Q|\le q(s)$ because $A=2D(\sqrt q)$ is convex increasing in $q$ by the positive power series of $D$, and the geometric mean is at most the arithmetic mean. Moreover
$$
s|Q|/q(s)\le |uv|
$$
by concavity of $\log j$ in $A$. Mix at $s$ with mean sign $Q/q(s)$. This preserves $G,Q$ and strictly reduces cost. Thus every contact lies on an axis. In both arguments the improvement is at least a positive constant times $(x_1-x_2)^2$ locally near any nonzero axial contact, by $A''<0$, $A'>0$ and $\lambda>0$. This will also give strict transverse curvature.

### Possible supports and computation

On the two axes the objectives in squared margin are
$$
F_+(s)=A(s)-bq(s)-\lambda s,\qquad F_-(t)=A(t)+bq(t)-K\lambda t .
$$
The second is strictly concave. The first has $F_+''=q''(R-b)$, hence is either strictly concave or strictly convex followed by strictly concave. Each has at most one positive maximizing argument, with strictly negative second derivative there. A positive minus contact excludes zero. A plus pair is necessary by $r\ge0$ and full power. Zero sign means force equal weights within each pair, since the sign-mean vectors of two positive pairs are linearly independent. The common $r$ fixes the orbit weights. This proves uniqueness. At $K=1$, uniform signs at common squared margin $p$ attain $A(p)$ by Jensen and give four symbols at all powers. At $K=\infty$ only the plus axis is available.

In the four-symbol phase solve
$$
F_+'(s)=F_-'(t)=0,\quad F_+(s)=F_-(t)>0,\quad
ys+(1-y)Kt=p,\quad yq(s)-(1-y)q(t)=\tanh b .
$$
Require $s,t,\lambda>0$, $0<y<1$, $b\ge0$. The shapes just proved guarantee global maximality, hence existence in this phase and uniqueness by the law and stationarity. The points are the preimages of $\pm(\sqrt s,\sqrt s)$ and $\pm(\sqrt t,-\sqrt t)$ with respective total weights $y,1-y$. In the ternary case set $t=0$ and use one zero symbol. In the binary case $y=1,s=p$. In each case capacity is
$$
yA(s)+(1-y)A(t)-D(yq(s)-(1-y)q(t)).
$$

### Transition tests for Claim 1

Write $B(s)=\operatorname{atanh}q(s)$ and
$$
b_0(s)=\frac{A-sA'}{q-sq'},\quad
\lambda_0(s)=A'-b_0q',\quad
p_T(s)=s\tanh(b_0)/q,\quad
K_T(s)=C_0(1+b_0)/\lambda_0 .
$$
Here and below unmarked functions on the right are evaluated at $s$. The ratio $b_0$ is the average of $R$ on $[0,s]$ weighted by $-xq''(x)$. Thus $R(0)<b_0<R(s)$, $b_0'>0$ and $b_0\to 2\log 2$ (the first derivatives decay exponentially by the curvature bounds). Since $R=T a/d<T$, $\lambda_0>0$. Differentiating $A-b_0q-\lambda_0 s=0$ gives $\lambda_0'=-b_0'q/s<0$. Consequently $p_T,K_T$ increase with strictly positive derivatives to infinity, using $q-sq'>0$.

For a binary input at $p=s$ the necessary parameters and height are
$$
b=B,\qquad \lambda_B=q'(T-B),\qquad
M=A-Bq-s\lambda_B=(q-sq')(b_0-B).
$$
There is a single positive zero $s_*$ of $M$ with $M'(s_*)<0$, as certified below. The plus-axis test is exactly $s\le s_*$, since then $M\ge0$, $\lambda_B\ge\lambda_0>0$ and $R>B$ at the stationary point. A ternary law with positive zero mass requires $b=b_0(s)$, $\lambda=\lambda_0(s)$ and $y=\tanh(b_0)/q<1$, equivalently $s>s_*$. It passes the plus-axis test and has $p=p_T(s)$. Its minus-axis test is simply $K\ge K_T(s)$ by $F_-'(0)\le0$. Omit that test for identical rows.

For $0<s<s_*$ define $t=t(s)$ by
$$
A(t)-t A'(t)+B(s)(q(t)-tq'(t))=M(s),\qquad
K_B(s)=\frac{A'(t)+B(s)q'(t)}{\lambda_B(s)} .
$$
The left side increases strictly from zero and exceeds $M$ at $t=s$, so $0<t<s$. At $K=K_B$ the minus-axis maximum just ties the plus maximum. Hence the binary test is $K\ge K_B(s)$. At $s=s_*$ it becomes $K\ge K_*:=K_T(s_*)$. Here $K_B$ tends to $K_*$ since $t\to0$. At zero $K_B$ tends to one.

The remaining fact is $K_B'>0$ on $(0,s_*)$. This gives the following exhaustive rules.

- For $1<K<K_*$ use binary up through $p=K_B^{-1}(K)$, then four symbols.
- For $K\ge K_*$ use binary up through $p=s_*$. For finite $K$ use ternary on $s_*<p\le p_T(K_T^{-1}(K))$, then four symbols. This ternary interval is empty at equality. For identical rows use ternary thereafter.

In particular the ternary window is present for an open set of **invertible** matrices, even with a nonzero second singular value. As a concrete example take $H$ with rows $(1,\pm1/4)$, so $c$ is the actual transmit cost and $K=16$. The window starts just above $2.053758305871\ldots$ and ends between $2.42937272551$ and $2.42937272553$.

### Finite inequalities used in the transition tests

Here is the reduction to the [rational certificate](code/scheduled_phases.py). Define
$$
v_0=\frac{q}{sq'},\quad T_q=\frac{dT}{dq},\quad
N=d(T-B)+B'-q'T_q=-\lambda_B'/q',\qquad
E=N-B'v_0=M'/(sq').
$$
For $s\le s_*$, $N=d(R-B)+B'>0$. On $[0,1.35]$ we have $B<R(0)$, and on $[1.35,4]$ we have $E<0$. At $4$, $B>2\log2$. These certified facts prove the unique crossing, including exclusion of all $s>4$ by monotonicity of $B$. They place
$$
2.053758305871<s_*<2.053758305872,\qquad
0.85357763944<\frac{K_*-1}{K_*+1}<0.85357763946 .
$$

Differentiating the height tie (stationarity cancels $t'$) gives
$$
K_B' t\lambda_B=B'q(t)-M'-K_B t\lambda_B'.
$$
If $E<0$ this is positive. Otherwise it suffices that $K_B t/s>E/N$. Since $t<s$ we have $K_B\ge(T+B)/(T-B)$. Also
$$
\frac{s^2}{2}(R(0)-B)dq'\le M
\le\frac{t^2}{2} C_0(1/2+2B/3).
$$
The lower estimate integrates $x(R(x)-B(s))(-q''(x))$ up to $s$ using decreasing $dq'$. The upper estimate integrates $x(-A''(x)-B(s)q''(x))$ up to $t$ using the curvature bounds. The checker verifies, on each remaining interval,
$$
N^2\left(\frac{T+B}{T-B}\right)^2
\frac{(R(0)-B)dq'}{C_0(1/2+2B/3)}>E^2
$$
whenever its upper bound on $E$ is nonnegative (it squares that upper bound to cover $E\ge0$).

For clarity, all quantities passed through the endpoint enclosure in the code are monotone. $q,B$ increase and $q',d$ decrease. The series $T=\sum_{k\ge0}q^k/(2k+1)$ gives increasing $T,T_q$. Also $v_0=e^{s/2}j(s)$ increases, and $B'=(-\log(1-q))'/(1+q)$ decreases by the polar mixture. The 42-term alternating expansions for $e^{-s/2}$ and $j$ have remainder between zero and the next term on $0\le s\le4$. The formula for $d$ uses integration by parts in $j$. Logarithms and square roots use the outward-rounded arithmetic of [four_points.py](code/four_points.py). The bisection cover uses 14 accepted intervals. The critical and example endpoints use separate rational brackets and monotonicity of $K_T,p_T$.

### Claim 2. Stability under row imbalance

We use $(p,K,\epsilon)$ as independent parameters of the positive definite cost. First fix a finite $K>1$ at $\epsilon=0$. The following localization applies at every finite positive $p$. Under parameter convergence the optimal outputs, prices and heights converge to their base values, and every contact is close to a base contact. Indeed the quadratic costs are uniformly equivalent and within factors $1+o(1)$ of the limiting cost. Budget comparison and continuity of the base capacity give convergence of capacities. Tightness, lower semicontinuity of cost and bounded continuous channel functions imply every weak limit of optimal laws is optimal. Prices converge by bracketing with fixed-step secants and using differentiability from the cited duality proof. Positive limiting price confines contacts to a common compact set, where the objectives converge uniformly.

Every nonzero base contact has negative definite Hessian. The axial second derivative is strictly negative by the shape proof and the transverse one by the quadratic improvement above ($x_1-x_2=4zw$). The mixed term vanishes by separate reflection symmetries. Thus for nearby dual and channel parameters each such pair has a unique analytic continuation as local maxima. At a zero contact the coefficient of $z^2$ is strictly negative, since $F_+$ ties zero at a positive maximum and is strictly convex then strictly concave. The coefficient of $w^2$ is negative except at $K=K_T(s)$, where it vanishes. In this exceptional case solve $F_z=0$ locally for $z=z(w)$ by the implicit function theorem. This is odd by central symmetry and maximizes in $z$ locally. The reduced objective $L(t)=F(z(w),w)$ is analytic in $t=w^2$ near zero, with $L(0)=0$. At the base $z(w)=0$ and $L''(0)=A''(0)+bq''(0)<0$. Thus nearby there is exactly one local maximizing orbit near zero, the origin if $L'(0)\le0$, otherwise a pair. Its height is a continuously differentiable function of parameters, with zero differential at the switch, since the interior critical point continues analytically through $t=0$ and $L(0)$ is identically zero.

Consequently near any base point there are at most two candidate orbits, and the principal pair must be used by weak convergence. Their $Q$ values are separated when two are present. A second nonzero pair has a sign-mean vector independent of the principal one. For a pair emerging from zero this follows by dividing its vector by $w$ and taking the limit, proportional to $(1,-1)$ since $z'(0)=0$ at the base. Hence the common output fixes the weights and all laws are unique locally. In interiors of the phases the support count persists by positive weights, localization and strictness at zero.

Here are details ensuring transitions cannot multiply on perturbation. By the **binary branch** we mean the local constrained maximum of $G-D(Q)$ on $c=p$ near the principal point. It continues analytically near a binary optimum. Its constrained Hessian is negative by that of $F$ and the additional term $-D''(Q)\nabla Q\nabla Q^\top$. The power multiplier is the derivative of the branch rate with respect to $p$. A binary optimum nearby must use this branch. To test it, use its own $b,\lambda$ and compare the principal height $M_B$ to the competing local height. This is sufficient as well as necessary by the strict gap outside the contact neighborhoods and uniform coercivity. At a direct transition with $K<K_*$ the derivative in $p$ of competing minus principal height is $t\lambda_B K_B'>0$ by the tie identity. The implicit function theorem therefore gives exactly one nearby transition, with binary optimality on the lower side including equality.

Near a ternary optimum or a binary tie with zero, the **ternary branch** uses principal weight $y$ and optimizes
$$
yG-D(yQ)\quad\text{subject to}\quad yc=p
$$
locally, temporarily allowing $y$ on either side of one. At the base, stationarity in $y$ is precisely $F=0$. The Lagrangian second variation is
$$
y\,\delta x^\top F''\delta x-D''(yQ)(Q\,\delta y+y\,\delta Q)^2
$$
in coordinates $x=(z,w)$, negative definite since $Q>0$. The constraint has nonzero gradient. The implicit function theorem gives a unique analytic stationary branch. At $s=s_*$ its $y$ decreases strictly with $p$, because $M'(s_*)<0$ gives $b_0'<B'$ there and $p_T'>0$. It meets $y=1$ exactly at the local binary equation $M_B=0$, by uniqueness of the stationary branches. At a ternary exit the test for this branch is $L'(0)\le0$. At the base this derivative equals $\lambda_0(K_T(s)-K)$ and thus crosses upwards with strictly positive derivative in $p$. These facts give simple transitions at both ends of any nonempty ternary window away from $K_*$.

At the meeting point $(s_*,K_*,0)$, let $p_0(K,\epsilon)$ solve $M_B=0$ locally. Evaluate $L'(0)$ there on the coincident branches. At $\epsilon=0$ the result is $C_0(1+B(s_*))-K\lambda_B(s_*)$, with strictly negative $K$ derivative. This defines an analytic $K_*(\epsilon)$ by vanishing, even under $w\mapsto-w$. For $p<p_0$ the ternary branch is infeasible. The binary height minus the competing height has strictly negative $p$ derivative nearby since it has derivative $M'(s_*)<0$ at the meeting point. At $p_0$ it is zero for $K\ge K_*(\epsilon)$ and negative otherwise. Thus the binary phase ends at $p_0$ or at a unique earlier crossing, respectively. For $p>p_0$ the binary height is negative, and the ternary test $L'(0)\le0$ holds on a nonempty initial interval exactly for $K>K_*(\epsilon)$ by its strictly positive $p$ derivative. In every remaining case the second orbit must be a nonzero pair. This proves the asserted local order, including the equality conventions.

These local arguments cover all powers uniformly for $K$ in a compact subinterval of $(1,\infty)$. At large powers use Claim 1 of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), whose sufficient threshold here is $p\ge6(1+K)$ by the trace identity. At small powers its Claim 3 proof is uniform locally in the matrix. Explicitly, one can choose normalized channel matrices continuously via the positive definite square root of the cost matrix. Along any sequence converging to a base matrix with $p\downarrow0$, the top singular gap stays positive, the uniform top pair gives the linear slope with uniform $O(p^2)$ error by Taylor expansion, and secants give convergence of prices to the limiting slope. The strict bound $G<\|H\|^2\|x\|^2/\pi$ for nonzero transmit $x$ then localizes contacts to zero as in that proof. Its angular implicit function and strict radial concavity arguments hold on a neighborhood with the matrix included as a parameter. This leaves a compact power range. For each fixed base $K$, take disjoint transition neighborhoods as above and cover the remaining closed phase interiors by finitely many stability neighborhoods. Shrinking the $K$ neighborhood preserves this description, and a finite subcover in $K$ gives the uniform assertion.

### Displacement of the meeting point

In this paragraph evaluate functions at $p=s_*$ and $K=K_*$ unless differentiating in $p$ at fixed $K$. Put $\lambda=\lambda_B$, $E_0=m'(\sqrt p)^2=p(q')^2/q$ and
$$
H_2=-p q'-E_0,\qquad F_2=-pA'+E_0/(1-q),\qquad
h_2=K\lambda-F_2+B H_2,\qquad a_2=\lambda/h_2 .
$$
Indeed at fixed $s=z^2$ the coefficients of $w^2$ in $Q,G$ are $m m''-(m')^2$ and $f''$, giving $H_2,F_2$ at $s=p$. Use $r_1=w/z$ on the binary branch, so $z^2=p/(1+2\epsilon r_1+K r_1^2)$. The quadratic terms of the binary rate at fixed $p$ are $-2p\lambda\epsilon r_1-p h_2 r_1^2$, with $h_2>0$ by transverse strictness. Thus $r_1=-a_2\epsilon+O(\epsilon^3)$ by symmetry. The coefficients of $\epsilon^2$ in the optimized binary rate and $b$ are respectively
$$
W=p\lambda a_2,\qquad
b_2=p\frac{q'(2a_2-Ka_2^2)+H_2a_2^2}{1-q^2}.
$$
The corresponding price coefficient is $W'$. Since $M_B$ equals binary rate minus $(\log\cosh b+p\lambda_{\rm branch})$, its coefficient is $W-q b_2-pW'$. Its unperturbed value is independent of $K$. Hence the power at the meeting point is $s_*+p_2\epsilon^2+O(\epsilon^4)$ with
$$
p_2=\frac{W-q b_2-pW'}{q B'+p\lambda'} .
$$
For the second equation, eliminating $z$ from the quadratic part of $F$ at the origin gives exactly
$$
L'(0)=C_0(1+b)-K\lambda_{\rm branch}
+\frac{\lambda_{\rm branch}^2\epsilon^2}{\lambda_{\rm branch}-C_0(1-b)} .
$$
Consequently
$$
k_2=\frac{(C_0 B'-K\lambda')p_2+C_0 b_2-KW'
+\lambda^2/(\lambda-C_0(1-B))}{\lambda}.
$$
The same certificate encloses $-0.001397<p_2<-0.001395$ and gives the claimed bound on $k_2$. For unequal rows $K$ here is the **cost coefficient** defined above, no longer the squared singular value ratio.

## Verification

Run from the repository root with Python 3.9 or later.

```text
python3 -B attempts/one-bit-mimo-capacity/code/scheduled_phases.py
python3 -B attempts/one-bit-mimo-capacity/code/four_points.py
```

Both passed locally. The first checks the finite inequalities used in the proof and the endpoint and perturbation enclosures. The second reruns the previous high-power certificate. Neither checks the analytic arguments. No independent review or formal verification. The problem is marked as awaiting a frozen Lean statement. The existing paper support modules on entropy bounds, identical rows and reconstruction do not certify this phase diagram.

## Dead ends

At fixed mean squared margin, the equal-margin mixture has the wrong correlation inequality for $uv<0$. Matching conditional entropy instead fixes this. For general unequal row norms the term $2\epsilon zw$ can favor an off-axis input to first order in its transverse displacement, while the replacement gains only quadratically. Thus the global axis argument stops there. I have no global phase count or sharp support bound for arbitrary imbalance. The previous compact optimization remains applicable.

## References

- [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) and [2026-12-13-gemini-4-neon-audit.md](2026-12-13-gemini-4-neon-audit.md). The [combined preprint summary](https://www.gokhanmergen.com/agentic-information-theory/papers/one-bit-mimo-constellations.html) describes the earlier dual and extreme-power results. The extension here is the intermediate-power classification and its stability.
- J. Mo and R. W. Heath Jr., [author manuscript](https://arxiv.org/pdf/1410.7353), Proposition 2 and Section VIII-B. Their complex SIMO treatment considers a zero symbol at high SNR and computes constellations on a discretized input region. Here the interval of positive zero mass has two finite endpoints even for some full-rank real channels.
- [Convexity of the Capacity of One-Bit Quantized Additive White Gaussian Noise Channels](https://www.mdpi.com/2227-7390/10/22/4343), Mathematics 10 (2022), Theorem 1, proves convexity of the scalar conditional entropy in power. The argument here also needs monotonicity of the curvature ratio and concavity of log normalized sign bias in the entropy coordinate.
- Searches included real one-bit MIMO equal row norms, exact optimal input support, two-receiver SIMO ternary signaling, and one-bit quantized MIMO optimal constellations in 2025–26. I found no matching phase diagram in the sources checked. No priority claim.
