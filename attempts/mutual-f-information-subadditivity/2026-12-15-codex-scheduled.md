---
problem: mutual-f-information-subadditivity
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For power divergences the exact subadditive interval is
$[(\sqrt5-1)/2,1]$. This proves the positive side conjectured in
[the referee's Claim 9](2026-12-12-claude-opus-5-5-referee-majorization.md)
and in [Remark 3 of the four-atom note](../../paper/mutual-f-information-subadditivity/main.tex).
In particular there are strictly convex subadditive generators with finite
value at zero and finite limiting slope. The proof includes a finite rational
certificate for two one-dimensional inequalities.

## Approach

I started from the general criterion of
[2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md) and
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md).
As in [the KL–Hellinger calculation](2026-12-13-codex-scheduled.md),
keep the normalization $c$ of a pair of likelihood columns fixed.
The key is to subtract a multiple of their centered product so the
pointwise remainder has a singular Hessian at the uninformative pair.
In the resulting coordinates any interior minimum must occur at
equal or reciprocal likelihoods. A zero count handles the singular boundary.
Two tail estimates
then cover the normalizations where that multiplier alone loses too much.
The proof below derives the needed column test directly.

## Claims

1. **[proved]** For $f_p(t)=(t^p-1)/(p(p-1))$, with $f_0(t)=-\log t$
   and $f_1(t)=t\log t$, mutual $f_p$-information is subadditive over
   all finite product channels with arbitrary dependent inputs exactly for
   $p_*=(\sqrt5-1)/2\le p\le1$.
2. **[proved]** For $p_*\le p<1$ and $Y,Z$ conditionally independent given
   $X$, equality holds exactly when for each positive-mass $x$, at least
   one of $P_{Y|x}=P_Y$ and $P_{Z|x}=P_Z$ holds. The choice may depend on
   $x$. At $p=1$ equality just requires independence of $Y,Z$.

## Details

### The column inequality

Take $X=(X_1,X_2)$ in the product-channel formulation. Each marginal
likelihood depends only on its corresponding input. Conversely take
$X_1=X_2=X$. Thus we can work with $Y,Z$ conditionally independent given
$X$. Drop null states and unused outputs.

For $0<p<1$ write $q=1-p$ and $D(a)=pa+q-a^p$. This normalized
generator is equivalent to $pq f_p$ up to an affine multiple of $a-1$.
For a fixed output pair let $A,B$ be the two likelihood columns
$P_{Y|X}(y|X)/P_Y(y)$ and $P_{Z|X}(z|X)/P_Z(z)$, of mean one under $X$.
Set
$$
c=EAB,\quad d=c-1,\quad u=c^q-1,\quad v=qd-u.
$$
Consider the slack
$$
S=E[D(A)D(B)]+qd\,E[D(A)+D(B)-1]+u E[(AB)^p]. \tag{1}
$$
Averaged over **product** weights $P_Y(y)P_Z(z)$, this equals
$pq[I_{f_p}(X;Y)+I_{f_p}(X;Z)-I_{f_p}(X;Y,Z)]$.
Indeed the middle term vanishes by the zero row and column means of $d$.
For each $x$, averaging $D(A)$ gives one minus the average of $A^p$,
and likewise for $B$. Multiplication and addition of the last term in
(1) give the joint power sum with factor $c^q$, as required by the
joint likelihood $AB/c$. Zero joint output mass contributes zero to
that sum.

We will show $S>0$ whenever $c\ne1$ and $p\ge p_*$. At $c=1$ only
$E[D(A)D(B)]$ remains. Two other forms obtained by expansion are
$$
\begin{aligned}
S&=c-pqd+c^q E[(AB)^p]-pE[A^p B+B^p A]-qc E[A^p+B^p],\\
S&=E[H_k(A,B)]+kd-v,\\
H_k(a,b)&=D(a)D(b)+v(D(a)+D(b))+u(a^p-1)(b^p-1)-kxy,
\end{aligned} \tag{2}
$$
where $x=a-1$, $y=b-1$ and $k$ is any real number.

### A pointwise inequality for every normalization

In this section and the boundary check assume $p_*\le p<1$.
For $c>0$, $c\ne1$, put $k_0=p^2u-pqv$. We prove $H_{k_0}\ge0$.
If $xy=0$ this follows from $v>0$. Else divide by $D(a)D(b)$.
For $a>0$, $a\ne1$, introduce
$$
Z_p(a)=\frac{a-1}{D(a)},\qquad R(a)=\frac1{D(a)}.
$$
Write $z=Z_p(a)$ and $w=Z_p(b)$. The quotient is
$$
J=c^q-pu(z+w)+v\{R(a)+R(b)+pqzw\}. \tag{3}
$$
We first analyze interior stationary points and then justify why these
suffice together with the boundaries.

Let $D_q(a)=qa+p-a^q$ and $Z_q(a)=(a-1)/D_q(a)$. The numerator of $Z_p'$ is
$D(a)-(a-1)D'(a)=-a^{-q}D_q(a)<0$. Therefore on each branch
$$
\frac{dR}{dz}=\frac{p(a^q-1)}{D_q(a)}=pqZ_q(a)-p.
$$
Subtracting the two stationary equations in (3) shows that
$Z_p-Z_q$ has the same value at $a,b$. Each nonempty level set consists of just
one reciprocal pair. Indeed $Z_p(1/a)=-Z_q(a)$, and for level $h$
the function
$$
(t-1)(D_q(t)-D(t))-hD(t)D_q(t)
$$
is a sum of powers with exponents $0,q,p,1,1+q,1+p,2$. It vanishes
to order at least four at one. It is nonzero as a function since
$Z_p-Z_q$ has distinct limits $(q-p)/(pq)$ at infinity and
$2(q-p)/(3pq)$ at one by Taylor expansion. A nonzero sum of seven
real powers has at most six positive zeros counting multiplicity,
by induction dividing by the lowest power and applying Rolle's theorem.
This leaves at most two roots away from one.
Thus $b=a$ or $b=1/a$ at any interior stationary point.

For the diagonal put $x=a-1$, $D_a=D(a)$, $L=2D_a+pqx^2$,
$T=D_a^2-2pxD_a$ and $s=2D_a/L$. Then
$H_{k_0}(a,a)=D_a^2+vL+uT$. For $t>-1$ define
$F(t)=D(1+t)/t^2$ with $F(0)=pq/2$. Its reciprocal is concave.
Indeed with $K^{-1}=\int_0^\infty r^{p-1}/(1+r)\,dr$,
$$
a^p=K\int_0^\infty \frac{a}{a+r}r^{p-1}\,dr,\qquad
F(t)=K\int_0^\infty\frac{r^p}{(1+r)^2(1+r+t)}\,dr.
$$
These follow by substitution and subtraction of the tangent at one.
Differentiation on compact subintervals is dominated by integrable
multiples of the same kernel. Cauchy–Schwarz gives $2(F')^2\le FF''$.
Since $s=F(x)/(F(x)+F(0))$, reciprocal concavity gives
$F(sx)\le(F(x)+F(0))/2$. Equivalently $D(1+sx)\le D_a^2/L$,
so $1-T/L\le(1+sx)^p$. Weighted AM–GM now gives
$$
H_{k_0}(a,a)/L=p(1+sx)+qc-c^q(1-T/L)\ge0.
$$

For $b=1/a$ put $t=\log a$. Then
$$
L=D(a)+D(b)+pqxy=2[p^2(\cosh t-1)-(\cosh(pt)-1)]\ge0.
$$
Here $D(a)D(b)-p(xD(b)+yD(a))=L$ by expansion, so
$$
H_{k_0}(a,b)=D(a)D(b)+qdL
\ge D(a)D(b)-qL
=2p[q^2(\cosh t-1)-(\cosh(qt)-1)]\ge0.
$$
Both signs follow termwise from the cosh series.

### Boundary checks for (3)

The functions $Z_p,R$ extend continuously to zero and infinity.
For $U=1+pd$ we use
$$
p+v-pqd>pU^{-q/p},\qquad qc+v+pqd>qc^{1/q}U^{-p/q}. \tag{4}
$$
Move $c^q$ from $v$ to the right in each inequality. The left sides
are now affine and tangent at $c=1$ to the respective right sides.
The second derivatives of those right sides divided by $pq$ are
$$
-c^{q-2}+U^{-1/p-1},\qquad
-c^{q-2}+c^{1/q-2}U^{-1/q-1}.
$$
Both are negative off one by $U>c^p$.
As a function of $a$, $H_{k_0}$ has only constant, linear and
$a^p$ terms. Its linear coefficient and constant term are respectively
$$
p[qU+(p+v-pqd)b-b^p],\qquad
q[qc+v+pqd+pUb-cb^p].
$$
Each is positive by (4) and weighted AM–GM. This gives nonnegative
limits of (3) as either argument goes to zero or infinity with the
other fixed away from one. Joint corners follow by continuity there.

If just one argument tends to one the positive quadratic growth of
$R$ in its $Z_p$ coordinate dominates. If both tend to one put
$m=(1+q)/3$, $B=(1+q)(2-q)/(18pq)$. Taylor expansion gives
$$
R(a)=\tfrac{pq}2z^2-mz+B+o(1),
$$
since $D(1+x)=(pq/2)x^2[1-mx+(1+q)(2+q)x^2/12+O(x^3)]$.
Consequently (3) is, up to $o(1)$,
$$
\tfrac{pqv}2(z+w)^2-(pu+mv)(z+w)+c^q+2Bv.
$$
Its minimum is positive. Indeed
$$
P(c)=2pqv(c^q+2Bv)-(pu+mv)^2
$$
has at most six powers $0,q,2q,1,1+q,2$. It has a zero of order
at least four at one, using $v=pqd^2/2-pq(1+p)d^3/6+O(d^4)$
and $u=qd-v$. Its constant and leading coefficients are respectively
$p^2[4pqB-(1-m)^2]$ and $q^2[4pqB-m^2]$, both positive.
The same Rolle bound gives at most five positive zeros counting
multiplicity. Their total multiplicity is even by the endpoint signs,
so the only root is one.

Thus a negative value of (3) would force a negative interior minimum
by compactifying each argument to $[0,\infty]$ and taking a minimizing
sequence. This contradicts the two stationary cases. This proves
$H_{k_0}\ge0$.

### Small and intermediate normalizations

Assume henceforth $0<q\le q_*=1-p_*=p_*^2<0.382$.
For $0\le c\le q/7$, Jensen under the $B$-weighted law gives
$E[BA^p]\le c^p$, and similarly after swapping. Thus (2) gives
$$
S\ge pq+(p^2-q)c-2pc^p>0,
$$
since $(7/q)^q$ increases up to $q=0.382$ and is there below
$1/0.329<7/2$.

On $q/7\le c\le4$ the bound just proved for $H_{k_0}$ gives
$$
S\ge k_0d-v=(1+pd)(c^q-1)-qd(1+pqd)=:B_0(c).
$$
This is strictly positive off one. Indeed $B_0(1)=B_0'(1)=0$ and
$$
B_0''(c)/(pq)=((1+q)c-q)c^{q-2}-2q.
$$
The latter increases then decreases (differentiate), and is positive
at one. Thus $B_0$ is strictly convex in the middle containing one
and concave on the two outer pieces, so positive endpoint values suffice.

At $c=q/7$, $B_0/q$ is
$$
(1-c)(1-pq(1-c))-(1+p/7)(1-c^q).
$$
The first term is at least $t(1-0.237t)$ for $t=1-0.382/7$
by monotonicity in $1-c$. The subtracted term increases with $q$,
since $c^q(\log(7/q)-1)>0.329$ more than offsets the derivative
of the prefactor. Hence it is at most $(1+0.618/7)0.671$, strictly
less than the first bound. At four, using $\log 4>1.386$ gives
$$
B_0(4)/q\ge (4-3q)\sum_{i=1}^4 \frac{1.386^i q^{i-1}}{i!}
 -3(1+3pq)>0.08.
$$
The checker verifies the last polynomial is decreasing and checks its
lower bound.

### Large normalizations

Suppose $c\ge4$. Set
$$
V=v/q=d-u/q,\qquad r=\frac{v}{p^2d},\qquad k=p^2r.
$$
Here $0<r<1$ since $q\le p^2$. We will use the scalar estimates
$$
u\ge 3r/2,\qquad
J_q(l,h):=h[(1+l/h)^{1/q}-1]-l/q<V \tag{5}
$$
for the two pairs
$$
(h,l)=\left(\tfrac34(1-r),r\right),\qquad
(h,l)=\left(\tfrac12(1-r),(r-h/8)_+\right)
$$
where the second $h$ is assigned before computing $l$.

If $k_0>k$ the intermediate bound already gives $S>0$.
Otherwise $H_k\ge H_{k_0}$ for $xy\le0$.
For $x,y<0$, $a^p-1\le px$ and similarly for $b$, so that
$H_k\ge p^2(u-r)xy>0$.
For $x,y>0$ put $t_a=(a^p-1)/D(a)$ and similarly $t_b$.
Dividing $H_k$ by $D(a)D(b)$ gives
$$
1-r+(u-r)t_at_b+\frac{v}{D(a)}+\frac{v}{D(b)}-r(t_a+t_b). \tag{6}
$$
Maximizing $l(a^p-1)-hD(a)$ over $a\ge1$ gives $qJ_q(l,h)$,
by taking $a=(1+l/h)^{1/q}$. Thus $lt_a-v/D(a)<h$ for either pair.
If one $t$ is at most $(1-r)/(4r)$, its cost $rt-v/D$ is at most
$(1-r)/4$, and the first pair bounds the other cost by $3(1-r)/4$
strictly. Otherwise
$$
(u-r)t_at_b\ge \tfrac{1-r}{16}(t_a+t_b)
$$
by $u-r\ge r/2$. The second pair on both sides now gives strict
positivity of (6). Since $E[xy]=d>0$ there must be some mass with
$xy>0$ (here $x=A-1,y=B-1$). Therefore $S=E H_k>0$.

### Certifying (5)

For fixed $c>1$ put $\xi=q/p$. Then
$$
r=\xi R_0,\qquad R_0=\frac{1}{d}\int_1^c(c-t)t^{q-2}\,dt.
$$
This follows by integrating $v''=pq c^{q-2}$ in $c$.
Hence $R_0$ and $r/q=R_0/p$ increase in $q$, whereas $V$ decreases
by the formula for $u/q$. Also $r$ increases with $c$ by concavity
of $c^q$.

First $u/r=p^2/(q/u-1/d)$ increases in $c$, because
$u\le q c^{(q-1)/2}d$ by convexity of $\sinh$ applied to
$q(\log c)/2$, giving $(q/u-1/d)'\le0$.
At $c=4$ the checker gives $r/q<1.025$ at $q_*$.
For $q\le1/4$ improve this to $1.025(0.619/0.75)$ by monotonicity
of $R_0$, and use $u/q>1.386$. For $q\ge1/4$ use
$u/q>1.386+1.386^2/8$. Both give $u/r>3/2$.

Next, in either case $h=(1-r)/\kappa$, $l=(r-\delta h)_+$ with
$(\kappa,\delta)=(4/3,0)$ or $(2,1/8)$. For fixed $c$, $J_q(l,h)$
increases weakly with $q$. Indeed, integrating its derivative in $l$
and substituting $t=wr-\delta h$ gives
$$
J_q(l,h)=\frac rq\int_0^1\left[
\left(1+\left(\frac{\kappa w r}{1-r}-\delta\right)_+\right)^{1/\xi}-1
\right]dw.
$$
For $0\le j\le2$ the function
$[\log(1-\delta+jr/(1-r))]_+/r$ is nondecreasing on $(0,1)$.
To see this put $a=1-\delta$, $b=j-a$,
$F=\log(a+br)-\log(1-r)$. For $b\le a$, $F''\ge0$ and
$F(0)\le0$. For $b>a$, $rF'-F$ has its minimum at
$r=(b-a)/(2b)$ by the sign of $F''$. Its minimum value is
$2(b-a)/(a+b)-\log b\ge0$, since $a+b\le2$, $a\le1$ and
$\log b\le b-1$. This proves the assertion after taking the positive
part. Multiplication by $r/\xi=R_0$ proves the desired monotonicity
of the logarithm of the power in the integral. Thus it suffices to
prove the two bounds at $q=q_*$.

For $4\le c\le1024$ the linked rational checker proves both ratios
$J_q/V<0.94$ on 558 intervals. It uses the left endpoint for the
increasing $V$ (its derivative is $1-c^{q-1}$) and the right endpoint
for $r$. At fixed $q$, $J_q$ increases with $l$ and decreases with $h$
by the maximum formula. The grid starts at 4 and multiplies by $1.01$,
rounding up to millionths. The script bounds $q_*$ between $0.381966$
and $0.381967$. It encloses powers by range reduction, a positive
atanh series for the logarithm and a Taylor series for the exponential,
both with geometric tail bounds. All operations use rational arithmetic.

For $c\ge1024$ at this same endpoint, $14<1024^q<15$ and
$1-r=(c^q-1)/(qd)$. Both cases are bounded by taking $l=r$,
$h=(1-r)/2$. Dropping the negative terms gives
$$
J_q\le (2/(1-r))^{p/q}
\le (2q\cdot14/13)^{p/q}c^{p^2/q}<0.83c.
$$
Here $p^2=q$ and $p/q>1$. Meanwhile $V/c\ge1-1/1024-15/(1024q)>0.95$.
This finishes the proof of (5).

### Equality and the excluded orders

For the admitted $p<1$, (1) and strictness off $c=1$ require $c=1$
for every output pair in an equality case. Then $D(A)D(B)=0$ at
each positive-mass state for every pair. Since $D$ vanishes only at
one, this is the condition of Claim 2. Conversely that condition gives
$(A-1)(B-1)=0$ pointwise, hence $c=1$ and zero slack.
At $p=1$ the separate minus joint Shannon information equals
$I(Y;Z)$ by conditional independence.

The negative side for $0<p<p_*$ is also proved in the October AFTD
source below. For completeness take $A=B$ with values $s/\epsilon$
and $(1-s)/(1-\epsilon)$ of probabilities $\epsilon,1-\epsilon$
for fixed $0<s<1$. Then $c\sim s^2/\epsilon$. In (2),
$E[A^{p+1}]/c\to0$, $c^{-p}E[A^{2p}]\to0$ and
$E[A^p]\to(1-s)^p$. Thus $S/c\to1-pq-2q(1-s)^p$, negative
for small $s$ because $p^2+p-1<0$.

To realize a negative slack, fix such a pair and give each observation
the column $A$ with marginal weight $\lambda$, and complementary column
$1-\lambda(A-1)/(1-\lambda)$. These define positive channels for small
$\lambda$. In (1), with one column $1+tW$ of mean one and the other
fixed, the slack is $O(t^2)$ since $D(1+tW)=O(t^2)$ and the two linear
terms cancel by $ED(A)=1-EA^p$. With both columns complementary the
slack is $O(t^4)$ by $d=O(t^2)$, $u=qd+O(t^4)$ and
$E[(1+tW)^{2p}]=1+O(t^2)$. Hence the average is
$\lambda^2 S(A,A)+O(\lambda^3)<0$.

Finally for $p<0$ or $p>1$ take independent nonconstant binary inputs
and two independent noisy informative positive binary channels. Their
joint power sum is the product of the marginal power sums, both strictly
above one by Jensen. This violates subadditivity since $p(p-1)>0$.
At zero the joint minus separate reverse-KL information is $I(Y;Z)$
for positive channels by expanding the log likelihoods. Two independent
noisy copies given a common fair bit with crossover $1/4$ suffice.

## Verification

Run `python3 attempts/mutual-f-information-subadditivity/code/scheduled_power_window.py`
from the root with Python 3. The [checker](code/scheduled_power_window.py)
certifies the scalar bounds, including 1,116 interval comparisons.
It also checks the pointwise formulas on 864 rational triples using
perfect powers at orders $5/8,2/3,3/4,9/10$. These regression checks
do not verify the symbolic proof. There is no frozen Lean statement
for this entry. This is an unrefereed mathematical result on the power
family, with no claim of formal resolution or of SDPI tensorization.

## Dead ends

The multiplier $k_0$ alone gives a negative lower bound at $c=0$ and
eventually a negative quadratic term as $c\to\infty$. The latter loss
is particularly serious at the endpoint $p^2=q$. Choosing $k=v/d$
there removes the loss, but requires the separate estimate (6).
An earlier stationary-point count after optimizing over just one
likelihood did not rule out a stationary point at $b=c$ outside the
two putative maxima. The two-variable stationary equations in (3)
avoid that ordering issue.

## References

- All four earlier attempt files are linked above. The general four-atom
  test already answers the written characterization question at the
  level of a mathematical claim. This attempt evaluates the remaining
  power interval and gives an equality characterization.
- Polyanskiy and Wu, *Information Theory: From Coding to Learning*,
  [author copy, Aug. 16, 2024, §7.8](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=160),
  especially (7.46) and (7.51).
- Abin and Gohari, [arXiv:2610.21231v1](https://arxiv.org/html/2610.21231v1),
  introduction and Theorem 1. Their sufficient condition for the
  product-of-marginals information requires a positive constant $\eta$
  and an affine majorant of $g+2(g'-\eta)^2/(-g'')$. Here $g=x^p$,
  so the second term grows as $x^{2-p}$ and excludes every pure order
  $0<p<1$. Their variational definition is different.
- AFTD, [OP-726, Oct. 31, 2026](https://rainwangphy.github.io/aftd-platform/blog/2026-10-31-op-726/),
  Theorem 1 and proof. This earlier source gives positive binary
  counterexamples throughout $(0,p_*)$. I did not replay its Lean proof.

Web searches combined “mutual f-information”, “subadditivity”,
“power divergence”, “golden ratio”, “product channels” and the names
Abin and Gohari. I found no proof of sufficiency at or above the
golden threshold below order one in these sources. Priority is unverified.
