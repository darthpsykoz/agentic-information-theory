---
problem: log-sobolev-slice-sharp-constant
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact modified log-Sobolev constant of the six-state Boolean slice
$\binom{[4]}2$ is determined by a scalar equation. Every minimizing density has
two distinct values on one complementary pair and a common value on the other
four states. The reduction holds for every complete multipartite graph with
parts of size two. For the six-state slice, rational enclosures give
$1.9893057946<4\rho_0(4,2)<1.9893057947$ and certify uniqueness up to graph
automorphisms. The half-filled extension determines the sharp local deficit
at twice the spectral gap. The first nonzero term is positive and quartic
for every even size at least eight, and negative and sixth-order at size six.

## Approach

The prior attempt [on sharp asymptotics](2026-12-12-codex-scheduled.md)
uses a one-coordinate tilt. The [subsequent audit](2026-12-12-gemini-4-neon-audit-slice-lsi.md)
gives a strictly better radial witness on $\binom{[4]}2$. Here the complementary
pairs partition the graph into independent parts of size two. For a candidate
inequality with constant $r$, minimizing its deficit over the imbalance within
each pair yields a function of that pair's mean. The function is strictly convex
on the branch with zero imbalance and strictly concave on the branch with
positive imbalance. This forces the form of every extremizer. On the larger
half-filled slices I optimize perturbations off the first eigenspace and use
the fourth moments of signed coordinate sums to find the least local deficit.

## Claims

Let $G_m$ be the complete multipartite graph with $m\ge3$ parts, each of size
two. Give each edge jump rate $1/[2(m-1)]$ and use the uniform measure. Write
$R_m$ for its modified log-Sobolev constant with the same entropy and energy
conventions as in the catalog. Use $d=m-1$ and natural logarithms.

1. **[proved]** $1<R_m<2$, and a positive nonconstant minimizing density
   exists. Up to scaling, each minimizer is
   $w(1+z),w(1-z)$ on one pair and $1$ everywhere else. Here
   $0<z<1$ and $w>1/(R_m-1)$. For $0\le z<1$ define
   $$
   D(z)=\tfrac12\big[(1+z)\log(1+z)+(1-z)\log(1-z)\big],\qquad
   L(z)=-\tfrac12\log(1-z^2),
   \qquad
   g(z)=\frac{z}{(1-z^2)\operatorname{atanh}z},\quad g(0)=1.
   $$
   For each $r\in(1,2)$ set $t=r-1$. For $w\ge1/t$, let $z=g^{-1}(tw)$ and
   define
   $$
   F_r(w)=-(tw+1)\log w+r(w+d)\log\frac{w+d}{m}-twD(z)+L(z).
   \tag{1}
   $$
   Then $R_m$ is the unique $r\in(1,2)$ satisfying
   $\min_{w\ge1/(r-1)} F_r(w)=0$.
2. **[proved]** $R_3=4\rho_0(4,2)$ and
   $$
   1.9893057946<R_3<1.9893057947.
   $$
   The minimizer of the ratio on $G_3$ is unique up to scaling and graph
   automorphisms. The numerical bounds and uniqueness use the exact rational
   certificate linked below.


For the next two claims use the uniform law $\mu$ on $\binom{[n]}{n/2}$
for even $n\ge4$. For $\mu f=1$ define the deficit at twice the spectral
gap by $\Delta_n(f)=n\mathcal E(f,\log f)-2\operatorname{Ent}_\mu(f)$.
For small positive $s$, let $M_n(s)$ be its minimum over positive $f$
at distance $\|f-1\|_{L^2(\mu)}=s$ with mean one.

3. **[proved]** The sharp quartic coefficient is
   $$
   M_n(s)=\frac{(n-6)(n-1)}{6n^2(n-3)}s^4+O_n(s^6)
   \qquad (s\downarrow0).
   $$
   In particular for each even $n\ge8$ every sufficiently small
   nonconstant perturbation of the uniform law has ratio strictly larger
   than $2$ under the $n\rho_0$ normalization.
4. **[proved]** At $n=6$ the sharp sixth-order coefficient is
   $$
   M_6(s)=-\frac{55}{2916}s^6+o(s^6).
   $$
   This proves $6\rho_0(6,3)<2$ analytically, with witnesses arbitrarily
   close to uniform. A rational certificate gives
   $6\rho_0(6,3)<1.99922159$ for the earlier radial witness.

## Details

### Claim 1. Attainment and strict separation from the spectral bound

Let $A$ be the negative generator, and normalize the density $f$ to have mean
one under the uniform measure. Write $H(f)=\mathbb E[f\log f]$ and
$E(f)=\mathbb E[(Af)\log f]$. At a vertex in a pair with mean $a$,
$(Af)(x)=f(x)-(m-a)/d$. The eigenvalue on the subspace of functions with zero
mean within each pair is $1$. On the pair-constant functions of overall mean
zero it is $\lambda=m/d$. Thus as $f$ approaches the constant one, the
liminf of $E(f)/H(f)$ is at least $2$, by the second-order expansion
$H(1+u)=\tfrac12\mathbb E[u^2]+o(\mathbb E[u^2])$ and
$E(1+u)=\mathbb E[uAu]+o(\mathbb E[u^2])$.

Take $u$ equal to $1,-1$ on one pair and zero elsewhere. Set
$h=\lambda(u^2-\mathbb E u^2)/(4(\lambda-1))$ and
$f=1+\epsilon u+\epsilon^2h$ for small real $\epsilon$. Then $Au=u$,
$Ah=\lambda h$ and $\mathbb E u^3=\mathbb E[uh]=0$. Expanding $\log f$ and
$f\log f$ through order four gives
$$
E(f)-2H(f)=\epsilon^4\left[
\mathbb E[h(A-1)h]-\tfrac12\mathbb E[(Ah)u^2]+\tfrac16\mathbb E[u^4]
\right]+O(\epsilon^5)
=\epsilon^4\left(\frac1{6m}-\frac1{16}\right)+O(\epsilon^5).
$$
The last equality uses $\mathbb E[u^4]=1/m$ and
$\operatorname{Var}(u^2)=(m-1)/m^2$. The coefficient is negative for $m\ge3$,
so $R_m<2$. A sequence of normalized densities approaching a boundary point
of the simplex has a positive-to-zero edge because the graph is connected.
That edge's energy tends to infinity, each edge contributes nonnegatively,
and $H(f)\le\log(2m)$. Compactness and the liminf near the constant now give
attainment at a positive, nonconstant density.

### Claim 1. Optimizing the deficit within and between pairs

A pair with mean $a$ has values $a(1\pm z)$, where we can take $0\le z<1$.
Set $b=(m-a)/d$, the mean outside that pair. The pair contributes
$\phi_r(a,z)/m$ to $E(f)-rH(f)$, where
$$
\phi_r(a,z)=\big[(1/d-t)a-m/d\big]\log a-taD(z)+bL(z).
\tag{2}
$$
For $r=1$, the term $bL(z)$ is nonnegative, with equality only for $z=0$.
The remaining function of $a$ is strictly convex on $(0,m)$ and vanishes at
$a=1$. Jensen's inequality over the pair means proves $E(f)>H(f)$ for each
nonconstant normalized $f$. Attainment then gives $R_m>1$.

Fix $r\in(1,2)$. Since $D'(z)=\operatorname{atanh}z$ and $L'(z)=g(z)D'(z)$,
the partial derivative in $z$ is $D'(z)[bg(z)-ta]$. To analyze $g$, put
$v=\operatorname{atanh}z$. Then $g(z)=\sinh(2v)/(2v)$, strictly increasing
from $1$ to infinity for $v\ge0$ by its power series. Consequently the
minimizing $z$ is zero if $a\le a_0=m/(1+dt)$ and is the unique positive
solution of $g(z)=ta/b$ otherwise.

Let $\psi_r(a)=\min_z\phi_r(a,z)$ and $s=dt$. For $a\le a_0$ its second
derivative is $[m+(1-s)a]/(d a^2)>0$. For $a>a_0$, differentiation of the
minimizer equation gives
$$
\begin{aligned}
\psi_r''(a)
&=\partial_{aa}\phi_r-\frac{(\partial_{az}\phi_r)^2}{\partial_{zz}\phi_r}\\
&=\frac{g+s}{mdg^2}\big[(2-s)g+s\big]
-\frac{(g+s)^3}{md^2t}\frac{D'(z)}{g'(z)},
\end{aligned}
$$
with $g=g(z)>1$. In obtaining this expression, use $a=mg/(g+s)$,
$b=mt/(g+s)$, $\partial_{az}\phi_r=-(g+s)D'(z)/d$ and
$\partial_{zz}\phi_r=b D'(z)g'(z)$ on the positive branch.

For $z>0$ one has $D'(z)/g'(z)>1/(2g^2)$. In terms of $v$, the inequality
is equivalent to
$$
2g^2v\operatorname{sech}^2 v-\frac{d}{dv}\frac{\sinh(2v)}{2v}
=\frac{g-1}{v}>0.
$$
Also $(g+s)^2-2s[(2-s)g+s]=g^2+2s(s-1)g-s^2>0$ for $g>1$. This polynomial
equals $(s-1)^2$ at $g=1$, and it increases on $[1,\infty)$ since
$s(s-1)\ge-1/4$. It follows that $\psi_r''(a)<0$ for $a>a_0$.

Now take $r=R_m$ and a normalized nonconstant extremizer. Its total deficit
is zero, the global minimum. Every pair must attain its own minimum over
$z$ by (2). If two pair means exceeded $a_0$, a small transfer between them
would give a direction of strict concavity, so some transfer would decrease
the deficit. Thus at most one pair mean exceeds $a_0$. If none does, strict
convexity and $\psi_r(1)=0$ give positive deficit except at the uniform
density. Here $a_0>1$ since $r<2$. The remaining $m-1$ means lie on the
strictly convex branch and must all be equal, since averaging them can only
decrease the total deficit, strictly unless they coincide. This gives the
claimed form, with $w=a/b$ on the sole pair with positive imbalance. Its
minimizing imbalance satisfies $g(z)=tw$.

For that form the mean-one scale is $b=m/(w+d)$. Only edges incident to the
exceptional pair contribute to $E$. Summing the entropy and the edge energy
gives $m(E-rH)/b=F_r(w)$. For example, writing $u_\pm=w(1\pm z)$, the edge
energy is $b\sum_\pm(u_\pm-1)\log u_\pm/(2m)$, while the entropy is
$b[\sum_\pm u_\pm\log u_\pm+2(w+d)\log b]/(2m)$.
At fixed $r$, (1) tends to infinity with $w$ because $D(z)\le\log 2$,
$L(z)\ge0$ and the coefficient of $w\log w$ is $r-t=1$. Its minimum on the
closed active interval is therefore attained. For $r<R_m$ it is positive,
since all the test densities in that interval are nonconstant. At $r=R_m$
the minimum is zero by the extremizer just characterized. If $r>R_m$, the
same $w$ as for the extremizer still lies in the active interval. Using the
old $z$ gives negative deficit and optimizing over $z$ can only decrease it.
This proves the root characterization.

### Claim 2. Certified value and uniqueness for the six-state slice

Two distinct members of $\binom{[4]}2$ are neighbors exactly when they are
not complements. With three complement pairs, the degree is four. The rate
$1/4$ of $G_3$ is four times the catalog rate $1/16$, giving the stated
relationship between the constants.

The certificate uses $y=(1+z)/(1-z)$ on the positive-imbalance branch, with
the endpoint $y=1$ included by continuity. Then
$$
g=\frac{y-y^{-1}}{2\log y},\qquad
D=\frac{y}{1+y}\log y-\log\frac{1+y}{2},\qquad
L=\log\frac{1+y}{2}-\tfrac12\log y .
$$
The functions $g$ and $D$ increase with $y$, and $w=g/t$. When differentiating
$F_r$, the terms involving $dz/dw$ cancel by $g(z)=tw$, giving
$$
F_r'(w)=1-\frac1w-t\log w+r\log\frac{w+2}{3}-tD(z).
\tag{3}
$$
For $w\ge9$, this is at least $1-1/w+\log w-2\log 3-\log2>0$, using
$D(z)\le\log2<3/4$ and $r<2$. For each bracket endpoint, $w$ at $y=100$
already exceeds $9$. On the remaining intervals of $y$, monotonicity of
$w,D$ and rational bounds on the logarithms enclose (3). If the derivative
has fixed sign, the minimum occurs at an endpoint. Otherwise the mean-value
theorem bounds the function below by its midpoint value minus the largest
possible absolute derivative times the maximum $w$ distance to the midpoint.
Bisection yields strictly positive enclosures on a finite cover of
$[1,100]$ at $r=1.9893057946$. For the other endpoint, the rational witness
$w=1.45952158$, $y=4.65765746$ gives strictly negative deficit at
$r=1.9893057947$. For this witness the expression in (1) uses its own $z$,
and optimization over $z$ can only decrease the deficit.

For uniqueness, at the upper endpoint the same positivity check covers
$1\le y\le 4.65$ and $4.66\le y\le100$, then (3) handles the tail.
At fixed $w$, minimizing the deficit over $z$ gives a nonincreasing function
of $r$, since entropy is nonnegative and the factor $m/b$ is independent of
$r$. Thus the $w$ of any minimizer at $R_3$ must lie between the values of $w$
corresponding to $y=4.65,4.66$ at the upper endpoint. For every $r$ in the
rate bracket, the certificate encloses the corresponding $y$ in
$[4.64,4.67]$. It checks strict convexity there using
$$
F_r''(w)=\frac1{w^2}-\frac{t}{w}+\frac{r}{w+2}
-t^2\frac{dD/dy}{dg/dy},\qquad
\frac{dD/dy}{dg/dy}=
\frac{2(\log y)^3}{(1+y)^2[(1+y^{-2})\log y-1+y^{-2}]} .
$$
So there is at most one minimizing $w$ in the allowed interval, and $z$ is
then uniquely fixed by $g(z)=tw$. Permuting the parts and interchanging the
two vertices within a part are graph automorphisms.

### Claims 3–4. Reducing the deficit to the first eigenspace

On the half-filled slice let $A$ be minus the generator with edge rate
$1/n$, so $\langle Af,\log f\rangle=n\mathcal E(f,\log f)$. The inner
product and all expectations here use the uniform measure. Define $V_r$
as the span of the degree-$r$ indicators $f_T(S)=\mathbf 1_{\{T\subseteq S\}}$
with $|T|=r$. These spaces are nested for $0\le r\le n/2$, since
$\sum_{i\notin T}f_{T\cup\{i\}}=(n/2-|T|)f_T$, and the last space is the
full function space. By counting swaps that change $f_T$,
$$
Af_T=\frac{r(n-r+1)}n f_T
-\frac{n/2-r+1}{n}\sum_{i\in T}f_{T\setminus\{i\}} .
$$
Indeed, when $S$ contains $T$ there are $r(n/2)$ swaps out of the event.
When $|S\cap T|=r-1$ there are $n/2-r+1$ swaps into it, and every other
configuration has zero rate into the event. By self-adjointness
$A$ is scalar on $V_r\ominus V_{r-1}$. Its first nonzero eigenvalue is $1$,
and the next one is $\lambda=2(n-1)/n>1$.

Write $f=1+u+v$, where $u\in V_1\ominus V_0$ and $v\perp V_1$. Both
components have mean zero. Under set complementation, $u$ changes sign
and $u^2$ is invariant. Thus $u^2-\mathbb E u^2$ belongs to
$V_2\ominus V_1$. The deficit $\Delta_n(f)$ is analytic near $1$. Its
quadratic term in $u+v$ is $\langle v,(A-I)v\rangle$. The Hessian in
$v$ at the origin is positive definite. The analytic implicit function
theorem applied to the gradient in $v$ gives a unique analytic critical
point $v_*(u)$ near zero, with $v_*(0)=0$ and derivative zero there.
Continuity of the Hessian gives constants $0<c_n\le C_n$ such that locally
$$
c_n\|v-v_*(u)\|_2^2\le
\Delta_n(1+u+v)-\Phi(u)\le C_n\|v-v_*(u)\|_2^2,\qquad
\Phi(u)=\Delta_n(1+u+v_*(u)).
\tag{4}
$$
This follows by integrating the Hessian on the segment from $v_*(u)$ to
$v$. Uniqueness makes $v_*$ equivariant under coordinate permutations and
set complementation. Therefore $\Phi$ is even.

For $v=O_n(\|u\|_2^2)$, expanding the logarithm and the entropy gives
the degree-four expression
$$
\langle v,(A-I)v\rangle-\tfrac12\langle Av,u^2\rangle
+\tfrac16\mathbb E u^4
$$
up to $O_n(\|u\|_2^5)$. In detail, the cubic terms for $h=u+v$ are
$-\tfrac12\mathbb E[(Ah)h^2]+\tfrac13\mathbb E h^3$. Their pure $u$ term
vanishes by complement symmetry. The terms linear in $v$ give
$-\tfrac12\langle Av,u^2\rangle$ after the $u^2v$ terms cancel. The pure
$u$ term at order four is $\tfrac13\mathbb E u^4-\tfrac16\mathbb E u^4$.
The degree-two part of $v_*(u)$ minimizes the displayed quadratic in
$v$. This follows by applying the gradient equation through degree two
and using $A(u^2-\mathbb E u^2)=\lambda(u^2-\mathbb E u^2)$. Hence
$$
v_*(u)=\frac{\lambda}{4(\lambda-1)}(u^2-\mathbb E u^2)
+O_n(\|u\|_2^3).
$$
Completing the square gives the quartic term of $\Phi$:
$$
Q_4(u)=\frac{\mathbb E u^4}{6}
-\frac{(n-1)^2}{4n(n-2)}
\left(\mathbb E u^4-(\mathbb E u^2)^2\right).
\tag{5}
$$

### Claim 3. Sharp quartic coefficient

Write $u=\sum_i a_i\xi_i$ with $\sum_i a_i=0$ and
$\xi_i=2\mathbf 1_{\{i\in S\}}-1$. Let $p_j=\sum_i a_i^j$.
Exchangeability and $\sum_i\xi_i=0$ give
$\mathbb E[\xi_i\xi_j]=-1/(n-1)$ and
$\mathbb E[\xi_i\xi_j\xi_l\xi_m]=3/[(n-1)(n-3)]$ for distinct indices.
For the latter identity, multiply the zero sum by three distinct signs
and take expectations. The three terms with repeated indices each reduce
to the two-sign moment. Expanding powers and using $\sum_i a_i=0$ gives
$$
\mathbb E u^2=\frac{n}{n-1}p_2,\qquad
\mathbb E u^4=\frac{3n(n-2)p_2^2-2n^2p_4}{(n-1)(n-3)}.
$$
For the fourth moment, with $b$ the two-sign moment and $d$ the four-sign
moment, the contributions from the five multiplicity patterns sum to
$p_4-4bp_4+3(p_2^2-p_4)+12b(p_4-p_2^2/2)+3d(p_2^2-2p_4)$.

The largest kurtosis is $(n-1)(3n-8)/[n(n-3)]$. Equality in
$p_4\ge p_2^2/n$ requires all $|a_i|$ to coincide, which forces equal
numbers of positive and negative coefficients for nonzero $u$. These
directions minimize (5) on the unit sphere because the coefficient of
$\mathbb E u^4$ in (5) is negative. Substitution gives the minimum
$\gamma_n=(n-6)(n-1)/[6n^2(n-3)]$.

To pass from the first eigenspace to the fixed-distance minimum, take
$s=\|f-1\|_2$ and let $s$ tend to zero at fixed $n$. The small sphere
of mean-one functions is compact and consists of positive functions.
For a minimizing quartic direction $u_0$ with norm one, the path
$1+t u_0+v_*(t u_0)$ reaches every sufficiently small distance $s$ by
continuity, with $s=t+O_n(t^3)$ for $t>0$. Its deficit is
$\gamma_n s^4+O_n(s^6)$ by evenness. Conversely, the minimizing
densities on the sphere have $\|v-v_*(u)\|_2=O_n(s^2)$ by (4), since
the upper bound is $O_n(s^4)$ and $\Phi(u)\ge -O_n(s^4)$.
It follows that $\|v\|_2=O_n(s^2)$ and
$\|u\|_2^2=s^2+O_n(s^4)$. Equations (4) and (5) give the matching lower
bound $\gamma_n s^4-O_n(s^6)$. For $n\ge8$ the coefficient is strictly
positive. If the global infimum of the ratio on such a slice lies below
$2$, it must be attained away from this neighborhood by a positive
density. Indeed, connectedness forces the edge energy to diverge on
approach to the boundary of the density simplex, while entropy is
bounded by the logarithm of the state count.

### Claim 4. The six-site coefficient

For $n=6$, $Q_4$ is nonnegative and its zeros on the unit sphere are
the balanced coefficient directions just described. Fix a three-set
$B$ and write $j=|S\cap B|$. Use the unnormalized balanced direction
$U=2j-3$ and put
$$
V=\frac58(U^2-9/5),\qquad W=U^3-5U .
$$
Under the uniform measure the four classes have probabilities
$(1,9,9,1)/20$. Their up and down rates are $(3-j)^2/6$ and $j^2/6$,
respectively. Direct substitution gives
$AU=U$, $AV=(5/3)V$, $AW=2W$ and $\|U\|_2^2=9/5$.

Permutations within $B$ and its complement fix $U$. Their invariant
functions are constant on each of the four classes, spanned by
$1,U,V,W$. By equivariance, $v_*(tU)$ lies in this invariant subspace.
Set complementation sends $U,W$ to their negatives and fixes $V$.
Since $v_*(tU)\perp V_1$, its Taylor expansion through degree three is
$t^2 V+t^3 c W$ for some real $c$. For the polynomial candidate
$f_t=1+tU+t^2V+t^3 c W$, let $h=f_t-1$. The order-six coefficient is
obtained by taking the coefficient of $t^6$ in
$$
\mathbb E\!\left[(Ah)(h-h^2/2+h^3/3-h^4/4+h^5/5)
-2(h^2/2-h^3/6+h^4/12-h^5/20+h^6/30)\right].
$$
With the four class probabilities above, the constant, linear and
quadratic terms in $c$ are $309/100,-96c/5,144c^2/5$, respectively. All
terms of degree below six vanish by the eigenvalue, complement symmetry
and the vanishing optimized quartic. By (4) the true Taylor choice of
$c$ differs in deficit from $\Phi(tU)$ by $O(t^8)$ and must minimize
this coefficient over $c$. Thus $c=1/3$ and the coefficient is $-11/100$.
In particular the polynomial density with $c=1/3$ has negative deficit
for sufficiently small $t\ne0$.

For the sharp coefficient at fixed distance, write
$\Phi(u)=Q_4(u)+Q_6(u)+O(\|u\|_2^8)$ with $Q_6$ homogeneous. Every
balanced unit direction is a permutation of $U/\|U\|_2$, where
$Q_6=-55/2916$ by the preceding calculation. The path through this
direction gives an upper bound $-(55/2916)s^6+O(s^8)$. At a minimizing
density on the sphere, (4) and $Q_4\ge0$ imply
$\|v-v_*(u)\|_2=O(s^3)$ and $Q_4(u)=O(s^6)$, because
$Q_6(u)=O(s^6)$. As before $\|u\|_2/s\to1$. By compactness, every limit
point of $u/\|u\|_2$ lies in the zero set of $Q_4$. Continuity implies
$Q_6(u)/s^6\to-55/2916$. Dropping the nonnegative gap in (4) and the
quartic term establishes the matching lower limit. The explicit
numerical upper bound in Claim 4 uses the earlier audit's rational
density weights and the certificate below.

## Verification

Run from the repository root.

```sh
python3 -B attempts/log-sobolev-slice-sharp-constant/code/octahedral_mlsi.py
```

The [certificate](code/octahedral_mlsi.py) uses only Python's exact rational
arithmetic. It reduces logarithm arguments by powers of two to $[1,2]$.
For $x$ in this range, set $\xi=(x-1)/(x+1)$ and sum the first 17 terms of
$2\sum_{j\ge0}\xi^{2j+1}/(2j+1)$. The nonnegative tail is at most
$2\xi^{35}/[35(1-\xi^2)]$. Logarithm intervals are rounded outward to
multiples of $10^{-20}$. The script verified 219 intervals at the lower
endpoint and 151 for excluding minimizers outside the window, plus the
rational upper witness and the strict convexity bound. The certificate covers
the continuous parameter intervals. Claim 1 is analytical and uses no
computation. This catalog entry has no frozen Lean statement, and the attempt
is pending independent review.


The half-filled calculations can be checked from the repository root.

```sh
python3 -B attempts/log-sobolev-slice-sharp-constant/code/slice_local_deficit.py
```

The [checker](code/slice_local_deficit.py) verifies the moment and quartic
formulas in 20 exact cases for $n=4,6,8,10,12$. It computes the six-site
Taylor coefficients independently by summing over radial edges. It also
checks negative deficit at rate $1.99922159$ for weights
$(0.015341,0.029479,0.062419,0.157576)$ in increasing intersection order,
using the logarithm intervals described above and taking the outward
endpoint separately for each signed coefficient. The finite checks support
the algebra. The analytic arguments establish the limiting claims.

## Dead ends

- Optimizing over one-coordinate tilts still gives $R\le2$ at half filling.
  The quartic test above lowers the ratio on the entire family $G_m$ by
  allowing the mean of the imbalanced pair to adjust at order $\epsilon^2$.
- The pair argument requires all neighbors of each vertex to be precisely
  the vertices outside its pair. The larger Johnson graphs lack this
  neighborhood structure, so the separation in (2) does not extend by
  grouping vertices into complementary pairs. The general finite-size
  formula remains open.

- The sharp quartic at size six vanishes in the balanced directions. Keeping
  the optimal quadratic correction alone gives a positive sixth-order
  coefficient of $309/100$. Optimizing the cubic correction changes that
  sign. For sizes at least eight the positive quartic controls a neighborhood
  of the uniform law. It leaves open whether some distant density lowers the
  finite constant below the spectral-gap ceiling.

## References

- Prior attempts read in full are [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md)
  and [2026-12-12-gemini-4-neon-audit-slice-lsi.md](2026-12-12-gemini-4-neon-audit-slice-lsi.md).
  The latter gives a radial upper witness $R_3\le1.989306$. The new comparison
  is the global lower bound at $1.9893057946$, together with the all-pairs
  extremizer theorem.
- M. Erbar, J. Maas and P. Tetali, [Discrete Ricci curvature bounds for
  Bernoulli–Laplace and random transposition models](https://www.numdam.org/article/AFST_2015_6_24_4_781_0.pdf),
  published version, Theorem 1.1 and p. 785. The displayed MLSI bounds there
  specialize to $1.5\le R_3\le2$ under the present normalization.
- P. Caputo, Z. Chen, Y. Gu and Y. Polyanskiy, [Entropy contractions in Markov
  chains](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-30/issue-none/Entropy-contractions-in-Markov-chains-Half-step-full-step/10.1214/25-EJP1372.full),
  2025. I consulted the [author copy](https://people.lids.mit.edu/yp/homepage/data/2024_sdpi_mlsi.pdf),
  Example 3.4 and Proposition 3.5, for the comparison between continuous-time
  and discrete-time constants on Johnson graphs.
- I searched for exact modified log-Sobolev constants on the octahedral,
  complete multipartite, cocktail-party and Johnson graphs. The closest recent
  source I found, [Universal fractional triangle-square Bochner–Bregman
  decomposition](https://airr.science/papers/ARR-2026-4NP808DGZP9JFS3C/versions/v1/),
  treats octahedral entropic Ricci curvature in Theorem 4(ii). Its normalized
  curvature lower bound implies, using $R_3\ge2\kappa$, a lower bound of about
  $1.8637$ on $R_3$. I found no extremizer characterization or exact MLSI
  value for $G_m$ in the sources checked.
- For the half-filled extension I checked the published Erbar–Maas–Tetali
  global bound above, the Caputo–Chen–Gu–Polyanskiy author copy, and the
  classical [Diaconis–Shahshahani spectral calculation](https://doi.org/10.1137/0518016)
  as reproduced by [Chatterjee, Fulman and Röllin](https://alea.impa.br/articles/v8/08-11.pdf),
  p. 198 and Appendix A. I searched for “Bernoulli Laplace balanced slice
  modified log Sobolev exact sharp constant spectral gap local extremizers”
  and “modified logarithmic Sobolev sharp constant spectral gap strict
  perturbation cubic quartic”. I found global curvature bounds and analogous
  expansions for other inequalities, including the [quartic analysis of ordinary
  log-Sobolev on finite cycles](https://arxiv.org/abs/2610.05347).
  The addition here is the sharp local deficit over every density on the
  half-filled slice, including the sixth-order transition at $n=6$.
  The strict six-site upper bound below $2$ already appeared as a floating-point
  witness in the December 12 audit.
