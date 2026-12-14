---
problem: optical-intensity-channel-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At very low positive mean, the average-only optical Gaussian optimizer can be computed by a contraction on its entire sequence of spacings and log mass ratios. The limiting spacing at fixed mean is twice the capacity slope in nats. The same equations with a finite endpoint give exact peak plateaus for **every** alphabet size. The loss from imposing an alphabet limit is asymptotic to half the first omitted probability in nats.

## Approach

Normalize the noise to $Z\sim N(0,1)$ and write $\phi,\Phi$ for its density and CDF. Use nats. Let $m=\mathcal E/\sigma$, $s=\sqrt{2\log(1/m)}$, $c=\phi(0)$, $C=C_A(m)$, $F_R=C_B(R,m/R)$ for $R\ge m$, and $C_{[n]}$ the Model A supremum with at most $n$ input values. Throughout **$s\ge100$**, equivalently $0<m\le e^{-5000}$. The cutoff is deliberately conservative.

The finite search in [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) already gives computability in principle. I sought equations for the actual atoms. Near the $j$th atom, its predecessor has exponentially more prior mass but competes on roughly half the noise samples. The stationarity equations become well conditioned if we keep the log likelihood ratio of those two atoms at their crossing scale. All other components together give an exponentially small perturbation, uniformly in $j$.

## Claims

1. **[proved]** For each $k=1,2,\ldots,\infty$, the iteration below on a radius-two box has contraction factor at most $1/4$. It specifies a law $P^{(k)}$ of mean $m$ on $0=x_0<x_1<\cdots$ with last index $k$ for finite $k$, probabilities $p_j$, and a number $t$. Use the parameters of the indicated law in each formula. With $q=P^{(k)}*\phi$, $i(x)=D(\phi(\cdot-x)\|q)$, set $V_k=i(0)+tm/2$. Then $C=V_\infty$ and $P^{(\infty)}$ is the unique optimizer. At fixed $m$, its spacings tend to $t=2C_A'(m)$ and $p_{j+1}/p_j\to e^{-t^2/2}$.

2. **[proved]** For finite $k$, $F_R=V_k$ exactly for $x_k\le R\le B_k$, with unique optimizer $P^{(k)}$ there. The endpoint $B_k$ is the unique root above $x_k$ of $i(x)=i(0)+tx/2$, and $B_k-x_k=t-2c+O(1/s)$. Moreover $C_{[k+1]}=V_k$ with the same unique optimizer even without a peak constraint.

3. **[proved]** Use the **infinite** law's parameters below. Uniformly in $k\ge1$,
   $$
   p_{k+1}/4\le C-C_{[k+1]}\le 2p_{k+1},\qquad
   C-C_{[k+1]}=(1/2+o(1))p_{k+1}\quad(s\to\infty).
   $$
   Thus at each fixed mean in the stated range the smallest alphabet within $\epsilon$ nats has size asymptotic to $(2/t^2)\log(1/\epsilon)$ as $\epsilon\downarrow0$. As $m\downarrow0$,
   $$
   \frac{C}{m}=\frac{s}{2}-c+\frac{\log s+1}{2s}+O(s^{-2}),
   \qquad C-C_{[2]}\sim\frac{m^2}{2s^2}\exp(2cs+2c^2-1).
   $$

4. **[proved]** At $m=e^{-5000}$, $49.628993061183<C_A(m)/m<49.628993061184$ in nats (rational certificate below).

## Details

### 1. The equations and their contraction

Use coordinates $v,b_j,\kappa_j$ ($1\le j\le k$), each in $[-2,2]$, with the sup norm. Define
$$
a=\sqrt{s^2+2\log s+2v},\quad t=a-b_1,\quad
d_j=t+b_j,\quad x_j=\sum_{h=1}^j d_h,\quad
r_j=\exp(-d_j^2/2+\kappa_j),\quad
R_j=\prod_{h=1}^j r_h,\quad p_j=R_j/\sum_{h=0}^k R_h .
$$
Empty products are one. In particular $d_1=a$. We have $s\le a\le s+1$, $s-3\le t\le s+3$, $.95s\le d_j\le1.05s$ and $r_j\le\rho=e^{-.45s^2}$.

Define the local log mixture
$$
G_j(u)=\mathbb E\log\frac{q(x_j+u+Z)}{p_j\phi(u+Z)},\quad
G_j=G_j(0),\quad S_j=-G_j'(0)-d_j/2+c\kappa_j\quad(j\ge1),
$$
where $G_0$ is defined too. Then $i(x_j+u)=-\log p_j+u^2/2-G_j(u)$. Compute the following new coordinates in order, using old values except where marked by a hat.
$$
\widehat b_j=\frac{2(\kappa_j+G_j-G_{j-1})}{d_j},\qquad
\widehat\kappa_j=\frac{\widehat b_j/2+S_j}{c},\qquad
\widehat v=\widehat\kappa_1+\log(a/s)+\log p_0+
\log\left(1+\sum_{j=2}^k\frac{x_j R_j}{aR_1}\right).
$$
At a fixed point the last equation gives $\sum x_jp_j=m$ directly. The first two give, by successive differences and differentiation,
$$
H(x)=i(x)-i(0)-tx/2,\qquad H(x_j)=0,\quad H'(x_j)=0\ (j\ge1),\quad H(0)=0.
$$

**Local approximation.** The following estimates also control sensitivity to a distant cutoff. Use weights $w_j=1$, or $w_j=2^{j-k}$ for finite $k$ and $j\ge1$, with $w_0=w_v=w_1$. Dots denote differentiation along a segment with coordinate speeds bounded by the respective weights. Thus $|\dot d_j|\le2.01w_j$. For $j\ge1$ put
$$
L_j(u)=\mathbb E\log(1+\exp(-\kappa_j-d_j(u+Z))),\qquad L_0(u)=0 .
$$
For $|u|\le2$ the difference $G_j(u)-L_j(u)$ and its first two $u$ derivatives have magnitude at most $s^{-4}$. Their dotted versions have magnitude at most $s^{-4}w_j$. Deleting all indices above $k$ from an infinite vector changes the same local functions and derivatives for $0\le j\le k$ by at most $s^{-4}w_j$ with the geometric weights.

Here are details of the uniform error estimate. In the density ratio the term at index $j$ is one, and for $j>0$ the preceding term is exactly the exponential in $L_j$. Each remaining index $j\pm n$ has log term $U=\pm D y-B$, $y=u+Z$, $D$ the sum of the intervening $n$ spacings. Forward, $B=(D^2+\sum d_h^2)/2-\sum\kappa_h$. Backward, $n\ge2$ and $B=(D^2-\sum d_h^2)/2+\sum\kappa_h$. In both cases $B\ge .22n^2s^2$, using the pair products in the backward case. Therefore
$$
\mathbb E e^{U/8}=\exp((\pm Du-B)/8+D^2/128)\le e^{-.016n^2s^2}.
$$
The change in the log sum from adding terms is bounded by $\sum 8e^{U/8}$ since $\log(1+z)\le8z^{1/8}$. For the dotted difference, differentiate the log sum as a weighted average. Each added term has weight at most $e^{U/8}$ and its derivative of $U$ is bounded by $20\,2^n n^2(s+|y|)w_j$ by the formulas above. Subtract the original two-term average derivative, bounded by $1+2.01|y|$ times $w_j$. For $u$ derivatives, differentiate the Gaussian density instead, giving factors $1,Z,Z^2-1$. Under the exponential tilt, $Z$ has variance one and mean of magnitude $\le1.05ns/8$. Consequently all the bounds, after dividing dotted estimates by $w_j$, are dominated by
$$
\sum_{n\ge1}10^4\,2^n(ns)^4 e^{-.016n^2s^2}<s^{-4}.
$$
Indeed the first term is below $s^{-4}/2$ and the term ratio below $1/2$ for $s\ge100$. For deletion use just the log change, since $1/w_j\le2^n$ for omitted terms. These summable estimates justify differentiation by truncation. They apply unchanged to two-sided arrays of relative weights when the spacings and log ratios satisfy the same bounds.

**Bounds on the map.** Let $W$ be a standard logistic variable, so $\mathbb P(|W|>z)\le2e^{-z}$ for $z\ge0$. Writing the softplus as an expected positive part gives, for $d=d_j,\ \kappa=\kappa_j$,
$$
L_j(0)=d\,\mathbb E f((W-\kappa)/d),\quad f(z)=\phi(z)+z\Phi(z),\quad
-L_j'(0)=d\,\mathbb E\Phi((W-\kappa)/d).
$$
This follows by integrating the logistic CDF and then averaging over $Z$. The second and third absolute moments of $W-\kappa$ are at most $8,68$ by symmetry and the tail bound. As $f''=\phi$ and $|\Phi(z)-1/2-cz|\le c|z|^3/6$,
$$
|G_j-cd_j+\kappa_j/2|\le4c/d_j+s^{-4}<.02,\qquad
|S_j|\le68c/(6d_j^2)+s^{-4}<.001 .
$$
Also $|\dot G_j|\le3w_j$ by differentiating the softplus. For $S_j$ use $|\phi(z)-c|\le cz^2/2$ as well, giving
$$
|\dot S_j|/w_j\le 4c/d_j^2+2.01\cdot(2c/3)68/d_j^3+s^{-4}<.001 .
$$
At $j=0$ use the error estimate alone for $G_0$.

It follows that $|\widehat b_1|<.84$, $|\widehat b_j|<.08$ for $j\ge2$ (use $|d_j-d_{j-1}|\le4$ and the two half-coefficients of $\kappa$), and $|\widehat\kappa_j|<1.1$. Since $w_{j-1}\le w_j$,
$$
|\dot{\widehat b}_j|/w_j\le(14+.84\cdot2.01)/95<.17,\qquad
|\dot{\widehat\kappa}_j|/w_j\le(.17/2+.001)/c<.22 .
$$
The two log corrections involving probabilities in $\widehat v$ together have magnitude below $s^{-4}$ and speed below $s^{-4}w_1$. Indeed $x_j/a\le2j$, $|\dot x_j|\le 2.01j 2^{j-1}w_1$, $|\dot{\log r_j}|\le3s\,2^{j-1}w_1$. Bound both series and their derivatives by $\sum_{n\ge1}100s(n+1)^2 2^n\rho^n<s^{-4}$, grouping by product length $n$. This last bound also covers the change on deleting indices above $k$ divided by $w_1$, since deleted products have length at least $k$. As $0\le\log(a/s)\le1/s$ and $|\dot{\log a}|\le w_1/s^2$, the box maps into itself with Lipschitz constant at most $1/4$ in either norm.

Thus a unique fixed point in the box exists, with sup error at most $2\cdot4^{-N}$ after $N$ steps from zero. Further, restricting the infinite fixed point to index $k$ gives a residual below $10s^{-4}$ in the weighted norm by the deletion bounds and update formulas. Hence the finite and infinite fixed points differ by at most $14s^{-4}w_j$ in each coordinate. In particular their $x_k$ differ by at most $60s^{-4}$ since $\sum_{j=1}^k w_j<2$.

### 2. Optimality on the whole domain

Near each positive atom,
$$
G_j''(u)\ge d_j\mathbb E\phi((W-\kappa_j)/d_j-u)-s^{-4}\ge .04 d_j-s^{-4}\qquad(|u|\le2).
$$
Indeed $\mathbb P(|W|\le3)>.90$ and $.90\phi(2+5/95)>.04$. Hence $H''\le-.025s$ there. At displacement $u$ to the right of any atom,
$$
H(x_j+u)=u(u-t)/2+G_j-G_j(u)\le u(u-t)/2+G_j .
$$
On $[2,d_{j+1}-2]$ compare the two endpoints by convexity. For $j\ge1$ the quadratic is at most $-.85s$ since $d_{j+1}\le t+.08$. For $j=0$ it is at most $-.5s$ since $d_1\le t+.84$. Here $G_j<.44s$ and $G_0\le s^{-4}$. On $[0,2]$ at the origin $H'(u)\le u-t/2+s^{-4}$. These bounds give strict negativity between the atoms. For the infinite law they also give
$$
-H(x)\ge .01\qquad\text{if }\operatorname{dist}(x,\{x_j\})\ge s^{-1/2},\quad x\ge0.
$$

For finite $k$, the last $G_k(u)$ is decreasing since all other terms have negative slopes in $u$. The quadratic bound gives negativity on $2\le u\le t-2$, and $H'(x_k+u)\ge u-t/2$ thereafter. Thus there is just one further zero, at $u\in(t-2,t)$, followed by strict positivity. For $u\ge t-2$, $G_k(u)=O(s^{-4})$ by the same fractional power estimate (the predecessor now has exponent $-\kappa_k-d_k(u+Z)$). Solving the quadratic using $G_k=ct+O(1)$ gives $u=t-2c+O(1/s)$.

For every competitor $Q$ supported where $H\le0$, of mean at most $m$, the exact identity is
$$
V_k-I(Q)=\tfrac t2(m-\mathbb E_Q X)+\mathbb E_Q[-H(X)]+D(q_Q\|q),\qquad q_Q=Q*\phi .
$$
Indeed $\int i\,dQ$ is finite by the affine bound, so the relative entropy chain rule applies. Equality holds for the constructed law and forces $q_Q=q$, hence $Q=P^{(k)}$ by Fourier transformation. In Model A this gives a supporting slope $t/2$. Every supporting slope must yield the same affine equality at $0,x_1$ by mixing in a point mass and differentiating $I-\lambda\mathbb E X$ at the optimum. The output divergence remainder is quadratic since $q\ge p_0\phi$ gives finite chi-square divergence for each fixed shift. Thus $C_A'(m)=t/2$.

For finite $k$ a smaller peak cannot attain $V_k$ by uniqueness at $x_k$ and compactness (output entropies are continuous under bounded input by Gaussian domination). At any larger peak than $B_k$, add mass $\eta$ at a point $z$ with $H(z)>0$ and adjust masses at $0,x_1$ to preserve mean and total mass. This is feasible for sufficiently small $\eta>0$, with gain $\eta H(z)-O(\eta^2)$ by the same chi-square argument. This proves the peak assertions.

The algorithm gives matching enclosures to arbitrary accuracy for computable $m$ in range. For example, compute $V_\infty$ via $V_k$ with the error in Claim 3, bounded by $2\rho^{k+1}$. For finite iteration and evaluation, integrate the log sums and their Gaussian score integrals on compact intervals with interval subdivision. The logs of the ratios defining $G_j(u)$ lie between zero and $\log(1/p_j)+(u+Z)^2/2$ since $q\le\phi(0)$, giving computable Gaussian tail bounds also after multiplication by $|Z|$. Enclose the fixed point by adding the stated iteration error before evaluating $V_k$. The simple final zero for $B_k$ can be bracketed by strict signs to arbitrary precision.

**Tail at fixed mean.** For $k=\infty$, the iteration preserves convergence of the two sequences $b_j,\kappa_j$ as $j\to\infty$. For each fixed number of neighbors this follows by continuity in the local spacings and ratios, and the omitted terms are uniformly summable by the local estimate. The sup limit of the iterates thus has convergent coordinates. At their limits $b,\kappa$ the local equations have the two-sided constant array with spacing $d=t+b$, ratio $\exp(-d^2/2+\kappa)$ and $G_j=G_{j-1}$. Hence $b=2\kappa/d$ and $c\kappa=b/2+S$. At this same $d$ with $\kappa=0$ the relative mixture sum is
$$
\sum_{\ell\in\mathbb Z}\exp(\ell d y-\ell(\ell+1)d^2/2).
$$
Replacing $\ell$ by $-1-\ell$ shows that its log at $-y$ equals its log at $y$ plus $dy$, so $-G'(0)=d/2$ and $S=0$. The bound on the derivative of $S$ at fixed spacing along constant $\kappa$ gives $|S|\le .001|\kappa|$. Since $1/d+.001<c$, both limits vanish. This proves Claim 1.

### 3. Cardinality and the cost of an omitted atom

In this section all unsubscripted law parameters are those of the infinite optimizer $P$. Put $p=p_{k+1}$.

**Achievability.** Remove the tail above $x_k$ and restore mass and mean by adding signed masses at $x_k,x_{k-1}$. The amount subtracted at $x_{k-1}$ is $\sum_{j>k}p_j(x_j-x_k)/d_k\le 2p$, and the addition at $x_k$ is at most $4p$, by the geometric bound on ratios. This gives a feasible law, with loss equal to its output divergence from $q$. Write $f,h$ for retained and removed output subdensities and $g$ for the signed correction. Then $|g|\le4\rho f$ and $\int g^2/f\le20\rho p$ by Cauchy–Schwarz on the components. For $\mathcal D(u,v)=u\log(u/v)-u+v$, Taylor expansion yields
$$
D(f+g\|f+h)=\int h\,A(h/f)+E,\quad
A(z)=1-\log(1+z)/z,\qquad |E|\le30\rho p .
$$
Indeed $\mathcal D(f,f+h)=hA(h/f)$, the integrated linear term has magnitude at most $4\rho\int h$, and the second derivative is at most $2/f$. This already gives loss $\le2p$.

Under the first omitted component at $y=x_{k+1}+Z$, the ratio of the last retained density to that component is $e^{-\kappa_{k+1}-d_{k+1} Z}$. The remaining earlier and later relative terms vanish uniformly for bounded $Z$ as $s\to\infty$, by the local estimate or the pointwise bound on $B$. Thus $A(h/f)$ tends to $\mathbf 1_{\{Z>0\}}$ for $Z\ne0$, uniformly in index at each such $Z$. Since $0\le A\le1$ and later mass is at most $p\rho/(1-\rho)$, the loss is $(1/2+o(1))p$ uniformly.

**Converse and exact identification.** Suppose a feasible $Q$ is supported on at most $k+1$ points and has loss at most $2p$. By the identity for $P$, $D(q_Q\|q)\le2p$, and $Q$ has at most $200p$ outside the disjoint neighborhoods $N_j=[x_j-r,x_j+r]\cap[0,\infty)$, $r=s^{-1/2}$. Put $E_i=[x_i+1,x_i+2]$ for $0\le i\le k$. On this interval the earlier components of $q$ contribute at most $.001$ times the $i$th density by the predecessor formula and the $B$ bound, and the total later probability is at most $2\rho p_i$. Thus
$$
.1p_i\le q(E_i)\le p_i,\qquad .09p_i\le q_Q(E_i)\le 2p_i .
$$
The second pair follows from $|\sqrt{q_Q(E_i)}-\sqrt{q(E_i)}|\le\sqrt{D(q_Q\|q)}$ and $p\le\rho p_i$. Indeed the reverse triangle inequality for square roots on an event bounds the difference by the Hellinger norm, whose square is at most KL by $-\log z\ge2(1-\sqrt z)$. Each input in $N_i$ puts at least $.05$ output probability on $E_i$ (integrate on $[1.1,1.9]$ in noise coordinates), hence $Q(N_i)\le40p_i$.

For any $j\ge1$ and $u>r$, inputs from $N_i$, $i<j$, with masses at most $40p_i$, together put at most
$$
40p_j\sum_{i<j}\exp\left(2(j-i)-.95s(j-i)(u-r)\right)
$$
above $x_j+u$. Indeed use the Gaussian tail bound $e^{-(x_j-x_i+u-r)^2/2}$, $p_i/p_j\le\exp(\sum_{h=i+1}^j d_h^2/2+2(j-i))$ and $(\sum d_h)^2\ge\sum d_h^2$. At $u=1$ this is below $.001p_j$. For the later neighborhoods use $T_j=[x_j+5,\infty)$. For $j=0$ there are no earlier components. For $j>0$ the same sum at $u=5$ bounds all earlier contributions to $q(T_j)$ by $10^{-6}p_j$. The $j$th contribution is at most $e^{-25/2}p_j$ and the later mass is at most $2\rho p_j$. Thus $q(T_j)<10^{-5}p_j$, and Hellinger gives $q_Q(T_j)<10^{-4}p_j$. Every input in a later neighborhood hits $T_j$ with probability at least $1/2$, so their total input mass is below $.001p_j$. Together with the $200p$ outside neighborhoods, all these contributions cannot supply $.09p_j$ if $N_j$ is empty of $Q$-mass. Thus each $N_0,\ldots,N_k$ contains exactly one atom and there are none elsewhere.

Consequently $Q$ has peak at most $x_k+r$, below the finite law's $B_k$ by the $60s^{-4}$ comparison and the plateau width. The constructed competitor from achievability also fits this peak bound. Hence $V_k=C_{[k+1]}$, and uniqueness follows from peak optimality.

Finally take $E=[x_{k+1}+2r,\infty)$. The preceding upper-tail sum gives $q_Q(E)/p\le40\sum_{n\ge1}\exp((2-.95\sqrt{s})n)<.023$ and this tends uniformly to zero. Meanwhile $q(E)/p\ge\Phi(-2r)>.41$. By data processing,
$$
D(q_Q\|q)\ge \mathcal D(q_Q(E),q(E))
\ge p\,\mathcal D(.023,.41)>p/4 .
$$
Letting $s$ grow gives the uniform lower coefficient $1/2$ as claimed. For fixed $m$, the ratio limit from Claim 1 implies $-\log p_{k+1}\sim kt^2/2$, giving the alphabet asymptotic by inversion.


**Expansion at low mean.** From the $b_1,S_1$ equations and the local estimates,
$$
\kappa_1=1+O(1/a),\quad v=1+O(1/a),\quad
b_1=2c+1/a+O(a^{-2}),\quad a=s+(\log s+1)/s+O(s^{-2}).
$$
Indeed $b_1=2c+\kappa_1/a+O(a^{-2})$ and $c\kappa_1=b_1/2+O(a^{-2})$. Similarly $b_2,\kappa_2=O(1/a)$ and
$$
d_2 b_2=2c(d_2-a)+\kappa_1+\kappa_2+O(1/a)=1-4c^2+O(1/a).
$$
Thus $d_2=a-2c-4c^2/a+O(a^{-2})$. Since $p_1=(m/a)(1+O(\rho))$, $p_2=p_1\exp(-d_2^2/2+\kappa_2)$ gives the binary loss in Claim 3.

For the capacity expansion it suffices to use $k=1$, since the loss divided by $m$ is exponentially small. The same first-coordinate expansion holds for $k=1$. In this paragraph let $p=m/a$ be its upper probability. Changing measure from $\phi$ to $\phi(\cdot-a)$ gives
$$
G_0=\frac{p}{1-p}\,\mathbb E g(\kappa_1+aZ),\qquad
g(z)=e^{-z}\log(1+e^z)=\int_0^1\frac{du}{1+u e^z}.
$$
Consequently $\mathbb E g(\kappa_1+aZ)=\mathbb E\Phi((W+J-\kappa_1)/a)$ for independent standard logistic $W$ and mean-one exponential $J$ (take $J=-\log u$). This is $1/2+O(1/a)$ by Lipschitz continuity. Therefore $i(0)/m=(-\log(1-p)-G_0)/m=1/(2a)+O(a^{-2})$. Adding $(a-b_1)/2$ proves the remaining expansion.

### 4. Rational certificate

Run [scheduled_optical.py](code/scheduled_optical.py) from the repository root with

```sh
python3 attempts/optical-intensity-channel-capacity/code/scheduled_optical.py
```

At $s=100$ the checker encloses 28 binary updates from zero, then adds $2\cdot4^{-28}$ to the coordinate error. For every iterate $0\le G_0\le r_1\le\rho$ by $\log(1+z)\le z$, and $-\rho\le\log p_0\le0$. Both are covered by $10^{-35}$. At the fixed point use $(1-\mathbb E g)/a$ for $i(0)/m$ with error at most $3p/a$ by the previous display. Together with the capacity correction $2\rho^2/m$ this costs less than $10^{-35}$.

For the expectations of $\Phi(T)$ and $f(T)$ use $T=(W-\kappa_1)/a$ or $(W+J-\kappa_1)/a$. Integrate the first seven terms of the exponential series for $\phi$ once or twice from zero, with initial values $\Phi(0)=1/2$, $f(0)=c$. By Taylor remainder the errors are bounded by
$$
\frac{\mathbb E|T|^j}{2^7\,7!\,15}\le
\frac{16(j+1)!}{100^j\,2^7\,7!\,15},\qquad j=15,16
$$
respectively, dropping $c$ and the additional denominator $16$ for the second integral. The moment bound follows by expanding $(|W|+J+2)^j$, using $\mathbb E|W|^h\le2h!$ and summing $\sum 2^h/h!=e^2$. For the polynomial terms, the logistic moment generating function is $\pi z/\sin(\pi z)$ for $|z|<1$ by integrating $(u/(1-u))^z$ on $(0,1)$ and Euler's beta and reflection formulas. The script inverts the reciprocal series, combines independent moments, and rounds rational intervals outward on a $10^{-40}$ grid. It uses integer square roots, Machin's arctangent formula with alternating remainders, and the atanh series with a geometric remainder for logarithms.

## Verification

The script also checks scalar margins in the error, contraction, curvature and probability estimates with rational inequalities. It certifies Claim 4 conditional on the analytical argument. As a separate floating-point check I solved the binary stationarity equation by direct Gaussian quadrature, obtaining $a\approx100.056172433891$ and $V_1/m\approx49.6289930611832$. To reproduce that diagnostic with mpmath 1.3.0 at 40 digits, integrate on $[-18,18]$ split at $0,\pm .02,\pm .2,\pm2$. Set $\kappa=a^2/2-5000-\log(a-m)$, $L=\kappa+aZ$ and solve $a/2-\mathbb E\log(1+e^L)/a=a\mathbb E[1/(1+e^L)]$ by secants from $100.055,100.058$. Add $(1-\mathbb E g(L))/a$ to either side. This diagnostic drops exponentially small terms and is not used as proof.

The catalog has `lean_status: pending` and no paired frozen statement. The existing optical paper Lean modules concern the Gaussian moments and dual bound. No formal resolution or independent review is claimed. The all-index estimates above are mathematical arguments, not extrapolations from a finite iteration.

## Dead ends

A fixed-mean exponential envelope alone cannot locate atoms in this limit. Its constants can depend on $m$, and the previous tail bound controls interval masses, not each individual atom. Also, simply dropping a small tail and using input divergence gives coefficient one at best. The output divergence detects that about half the omitted component is hidden by its predecessor. A converse using only the output event above the first omitted atom would leave open the possibility of spending one of the retained levels there. The neighborhood argument rules that out.

The explicit range is far below moderate operating powers. I do not have contraction bounds there, an elementary closed form, or a description of the optimizer in the gaps between successive peak plateaus.

## References

- [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) gives the fixed-mean cutoff order and near-capacity alphabet bounds from logarithmic to log raised to $3/2$. Here the low-mean alphabet law has a leading constant. [2026-12-12-claude-opus-5-5-dual-brackets.md](2026-12-12-claude-opus-5-5-dual-brackets.md) treats moderate means numerically. Its approximate spacings there are outside the present range.
- [2026-12-12-gemini-b1.md](2026-12-12-gemini-b1.md) and [2026-12-13-gemini-4-neon-audit.md](2026-12-13-gemini-4-neon-audit.md) concern in particular the binary plateau. The contraction supplies an independent existence proof and extends the plateau to all alphabet sizes. In the earlier binary expansion, the displayed lower bound for $d\ge1$ does not follow from $c>x_1^*/2$ in that file's notation, and $x_1^*d=1+O(1/x_1^*)$ alone does not imply the smaller remainder claimed in the next display. I use the expansion derived here.
- [Lapidoth, Moser and Wigger, arXiv:0903.1820](https://arxiv.org/pdf/0903.1820), Theorems 14–15 and Section 7, give the average-only bounds. [Longguang Li, arXiv:2310.15756](https://arxiv.org/pdf/2310.15756), Theorem 1, gives the leading $ms/2$. Claim 3 gives the next terms and the much smaller loss relative to optimized binary signaling.
- [Sharma and Shamai, 2010](https://www.pleiades.online/abstract/inftr/10/inftr0283_abstract.pdf), published abstract only, describes binary-to-ternary and some ternary-to-quaternary optical transitions. I also searched for low-SNR second-order optical capacity, average-only Gaussian optimal mass spacing, and finite-constellation transitions through December 2026. I did not find an all-index contraction, a limiting spacing at fixed low mean, or the half-mass loss in the material checked. No priority claim.
