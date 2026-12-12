---
problem: classical-capacity-additivity-threshold
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Minimum output entropy adds for two qubit-output channels of arbitrary finite input dimensions if **both maximum output Bloch lengths are at most $\sqrt{3/7}=0.654653\ldots$**. This raises the previous symmetric threshold $3/5$ past the $0.65$ counterexample to the conditional output method. The extra constraint comes from averaging orthogonal projections in the two Stinespring environments. It also gives a dimension-independent lower bound on the least joint output eigenvalue whenever neither channel can output a pure state.

## Approach

Write $R,S$ for the two maximum lengths. A qubit of Bloch length $r$ has eigenvalues $(1\pm r)/2$ and entropy $b(r)$ in nats. Thus the target for every joint output $\tau$ is $H(\tau)\ge b(R)+b(S)$. Changing to bits preserves the comparison. Product minimizers attain the right side by compactness. The [frozen question](../../lean/InfoTheory/Problems/ClassicalCapacityAdditivityThreshold.lean) asks if the opposite strict inequality is possible for any finite input dimensions.

I tried to prove the inequality by testing the linear functional $X\mapsto-\operatorname{Tr}X\log\tau$ on generators of the cone permitted by conditional output constraints. Some generators have a negative eigenvalue and can make this test fail on general states. The key is to bound how small a probability an actual output can assign to an entangled vector. If an eigenvalue is very small, its eigenvector must then have poor overlap with the dangerous direction of the generator. The proof uses this mismatch in the trace rearrangement inequality.

## Claims

1. **[proved]** Put $m=(1-R)/2$, $n=(1-S)/2$ and suppose $m,n>0$. For any unit two-qubit vector $v$ with Schmidt coefficients $\alpha,\beta$, put $C=2\alpha\beta$. Every joint output satisfies
   $$
   \langle v|\tau|v\rangle\ge L_* C,\qquad
   \lambda_{\min}(\tau)\ge \frac{mn L_*}{L_*+RS/2},
   \qquad L_*=\frac{nm^2+mn^2}{2}.
   $$
   When $R,S\le\sqrt{3/7}$ both bounds hold with the stronger $L_*=(m+n)/16$.
2. **[proved]** If $R,S\le\sqrt{3/7}$, then $H(\tau)\ge b(R)+b(S)$. In particular a violating pure input must give at least one radius above $\sqrt{3/7}$ **on its Schmidt supports**. The [December 11 result](2026-12-11-codex-scheduled.md) separately requires both restricted radii above $1/2$.

## Details

### 1. An averaged projection estimate

Write the first Stinespring isometry as $|0\rangle F_0+|1\rangle F_1$, so $\sum F_i^*F_i=I$. For a unit column $f$ set $F_f=f_0 F_0+f_1 F_1$. Then
$$
 mI\preceq A_f=F_f^*F_f\preceq(1-m)I
$$
by testing the output on $\bar f$. Let $P_f$ project onto the range of $F_f$, take $f^\perp=(-\bar f_1,\bar f_0)$ and set
$$
 B_f=F_{f^\perp}^*(I-P_f)F_{f^\perp},\qquad K_f=A_f^{-1}.
$$
Thus $0\preceq B_f\preceq I-A_f$. These objects depend only on the ray. With $\mu$ uniform probability on the complex projective line,
$$
 \int K_f B_f\,d\mu(f)=I. \tag{1}
$$
The order of the two factors matters. To verify (1), put $h=1+|z|^2$, $f=(1,z)/\sqrt h$, $T=F_0+zF_1$ and $T^+=(T^*T)^{-1}T^*$. Direct differentiation gives
$$
 \partial_{\bar z}(T^+ F_1)
 =(T^*T)^{-1} F_1^*(I-P_f)F_1
 =h^{-2}K_f B_f .
$$
Indeed $(I-P_f)F_1=(I-P_f)F_{f^\perp}/\sqrt h$. Integrate entrywise against $d^2z/\pi$. Here $\partial_{\bar z}=(\partial_x+i\partial_y)/2$ for $z=x+iy$. The right side uses $d\mu=d^2z/(\pi h^2)$. By Green's formula the left integral over a disk equals the boundary integral of $T^+ F_1\,dz/(2\pi i)$. Since $F_1$ is injective, $T^+F_1=I/z+O(|z|^{-2})$ at infinity. This proves (1).

It follows that
$$
 \int B_f\,d\mu(f)\succeq d(m)I,\qquad
 d(m)=\begin{cases}1/8 & R\le\sqrt{3/7},\\ m^2 &\text{otherwise}.\end{cases} \tag{2}
$$
In fact, on any unit vector $u$ write $w=\int\langle u,B_f u\rangle d\mu$. Cauchy–Schwarz in (1) gives $1\le\sqrt{w}/m$ since $B_f\preceq I$. For the improvement subtract $4I$ from $K_f$ to get
$$
 1\le 4w+\sqrt{w}\left(\int\langle u,g(A_f)u\rangle d\mu\right)^{1/2},
 \qquad g(x)=(1-x)(1/x-4)^2 .
$$
Here we used $B_f\preceq I-A_f$ between two copies of $K_f-4I$. Pair antipodal rays, for which $A_{f^\perp}=I-A_f$. Writing $U=1/(x(1-x))$, the average of $g(x),g(1-x)$ is $(U^2-11U+32)/2\le2$ on $4\le U\le7$. This interval covers the spectrum because $m(1-m)=(1-R^2)/4\ge1/7$. Thus $4w+\sqrt{2w}\ge1$, giving (2).

### Testing the joint output

Take a pure joint input $\psi$ and choose local bases so $v=\alpha|00\rangle+\beta|11\rangle$, $\alpha\ge\beta>0$. The probability in Claim 1 is $\|Y\psi\|^2$ with
$$
 Y=\alpha F_0\otimes G_0+\beta F_1\otimes G_1
$$
where $G$ denotes the second isometry's two rows. For each $f$ put
$$
 w^2=\alpha^2|f_1|^2+\beta^2|f_0|^2,\qquad
 g=(-\alpha f_1,\beta f_0)/w .
$$
Use $Q_g$ for the range projection of $G_g$ and $B'_g$ for its analogue of $B_f$. Expanding in $f,f^\perp$, the coefficient of $F_{f^\perp}$ in $Y$ is $wG_g$. Expanding on the other side, the coefficient of $G_{g^\perp}$ is $-(\alpha\beta/w)F_f$. Hence the two **orthogonal** projections $(I-P_f)\otimes Q_g$ and $P_f\otimes(I-Q_g)$ give
$$
 Y^*Y\succeq n w^2 B_f\otimes I
       +m\frac{\alpha^2\beta^2}{w^2}I\otimes B'_g .
$$
Divide by $w^2$ before averaging. In affine coordinates the map $f\mapsto g$ sends $z$ to $-\beta/(\alpha z)$, so $d\mu(g)=(\alpha\beta)^2w^{-4}d\mu(f)$. Thus (2) gives
$$
 Y^*Y\int w^{-2}d\mu(f)\succeq (n d(m)+m d(n)) I.
$$
The integral is $\int_0^1(\beta^2+(\alpha^2-\beta^2)s)^{-1}ds\le1/(\alpha\beta)$, since $|f_1|^2$ is uniform and the logarithmic mean dominates the geometric mean (equivalently $\sinh x\ge x$ for $x=\log(\alpha/\beta)$). This proves the probability bounds, also for $\beta=0$ by positivity and for mixed inputs by linearity.

### Generators and the least eigenvalue

A zero radius is replacement by the maximally mixed qubit, giving both claims directly. Otherwise let $\mathcal D_r$ be trace-preserving Bloch scaling by $r$. The rescaled output
$(\mathcal D_{1/R}\otimes\mathcal D_{1/S})(\tau)$ is block positive, meaning it has nonnegative expectations on product vectors. Each rescaled local channel is positive, so its adjoint sends positive effects to positive operators. By the two-qubit PPT criterion and cone duality, every trace-one block-positive matrix is a convex combination of pure states and their partial transposes. Indeed the dual of the intersection of the positive and partially transposed positive cones is their sum, which is closed since the traces of both summands are nonnegative and bound their norms. See Horodecki et al., Appendix, (27).

Consequently $\tau$ is a convex combination of generators
$$
 X=(\mathcal D_R\otimes\mathcal D_S)(|\phi\rangle\langle\phi|)
 \quad\text{and}\quad X^\Gamma
$$
where $\Gamma$ transposes the second qubit. Every $X\succeq mn I$ by expanding the two depolarizers into identity and replacement terms. In Schmidt bases let the squared coefficients of $\phi$ be $(1\pm\sqrt{1-t})/2$ for $0\le t\le1$. Define
$$
 P=RS,\quad a=(1+P)/4,\quad b=(1-P)/4,\quad
 c=|R-S|/4,\quad x_0=(R+S)/4,\quad
 x=x_0\sqrt{1-t},\quad y=\sqrt{c^2(1-t)+P^2t/4}.
$$
Here $b$ without an argument denotes a scalar. The eigenvalues of $X^\Gamma$ are
$$
 a\pm x,\qquad b\pm y. \tag{3}
$$
Indeed partial transposition moves the coherence $P\sqrt t/2$ to the exchange block, whose diagonals are $b\pm(R-S)\sqrt{1-t}/4$. The same formula applies to a test vector $v$ with $t=C^2$. By self-adjointness of the depolarizers and transpose, $\langle v|X^\Gamma|v\rangle$ is the expectation on $\phi$ of the corresponding partially transposed generator for $v$. Its minimum eigenvalue is at least $mn-PC/2$ since $a-x\ge mn$, $b-c\ge mn$ and $y\le c+PC/2$. Combining with $L_*C$ and minimizing the maximum of the two lines proves Claim 1.

### 2. Entropy comparison

Henceforth $R,S\le\sqrt{3/7}$. Use the rational constants
$$
 L=431/20000,\qquad M=149/5000,\qquad
 m_0=(1-\sqrt{3/7})/2,\qquad L<m_0/8,\quad L<M<m_0^2 .
$$
Let $p\le p_2\le p_3\le p_4$ be the eigenvalues of $\tau$. We need two floors.
- $p_2\ge M$. Reshape the linear combination of the two bottom eigenvectors into a two-by-two matrix. Its determinant is a homogeneous quadratic in the two complex coefficients and therefore has a nontrivial zero. This gives a product vector in their span. Every product expectation is at least $mn$.
- $p\ge L/2$. If its eigenvector has $C\ge1/2$ use Claim 1. Otherwise use (3) for that test vector. We have $c\le(2/5)(3/7-P)$ by bounding the larger radius by $\sqrt{3/7}$. Thus for any $t\le1/4$,
  $$
  b-y\ge (1-P)/4-(2/5)(3/7-P)-P/4\ge1/28>L .
  $$
  The other three eigenvalues are at least $mn$. For the bound on $c$, if $R$ is larger, then $R-S=R-P/R$ increases with $R$ at fixed $P$, and $1/(4\sqrt{3/7})<2/5$.

We will show $-\operatorname{Tr} Z\log\tau\ge b(R)+b(S)$ for every generator $Z$. Averaging proves the claim. For $Z=X$ use nonnegativity of relative entropy and King's depolarizing additivity theorem. For $Z=X^\Gamma$ the target is exactly the entropy of (3) at $t=0$.

Whenever (3) is nonnegative throughout an interval, its entropy is concave in $t$ there. Indeed $f(d+u)+f(d-u)$ for $f(z)=-z\log z$ is concave in $u^2$ by the expansion
$$
 2f(d)-dD(u/d),\qquad
 D(z)=(1+z)\log(1+z)+(1-z)\log(1-z)
 =\sum_{k\ge1}\frac{z^{2k}}{k(2k-1)} .
$$
For $P\le1/3$ both endpoints are positive semidefinite. At $t=1$ the spectrum is $(a,a,a,(1-3P)/4)$. Its deficit from $\log4$ is convex in $P$ and bounded above by $3P\log(4/3)\le P$ by the endpoint chord. The product deficit is $(D(R)+D(S))/2\ge P$. This proves the test by relative entropy for $P\le1/3$. For larger $P$ it suffices to handle $t\ge1/4$, provided the entropy itself at $1/4$ is at least the target. The certificate below does this, with no eigenvector correction at that endpoint needed because $b-y>L$ there.

### Paying for a small eigenvalue

Suppose $1/3\le P\le3/7$ and $1/4\le t\le1$. Write
$$
 r=\min(p/L,1),\quad q=b-y,\quad
 \Delta=\max(0,\min(2y,a-x-q)),\quad
 s=\tfrac12\max(0,1-r-c/y).
$$
Let $f_l(z)$ equal $f(z)$ for $z\ge l>0$ and its tangent $l-z(1+\log l)$ for $z<l$, including negative arguments. We claim
$$
 -\operatorname{Tr} X^\Gamma\log\tau
 \ge f(a+x)+f(a-x)+f(b+y)+f_{Lr}(q)
      +s\Delta\log(M/(Lr)). \tag{4}
$$

First sort (3) increasingly as $z_i$. Rearrangement bounds the left side below by $\sum_i -z_i\log p_i$ with $p_1=p$. Adding $\sum_i(p_i-z_i)=0$ gives the sum of tangents to $f$ at the $p_i$. The three positive entries other than $q$ contribute at least their $f$ values. If $q<Lr$ then $q$ is smallest since $a-x,b+y\ge M$, and the tangent at $p\ge Lr$ is at least the one at $Lr$ when evaluated at $q$. Otherwise the usual tangent inequality suffices.

It remains to account for the last term when $p<L$ and $\Delta>0$. In this case $q$ is uniquely smallest and $z_2-q=\Delta$. Denote its eigenvector by $\chi$ and the bottom eigenvector of $\tau$ by $v$. The excess over the rearranged trace is at least
$$
 (1-|\langle v,\chi\rangle|^2)\Delta\log(p_2/p).
$$
Indeed write the trace as the sum of a constant and the traces of $X^\Gamma$ on the bottom $j$ eigenspaces of $\tau$ weighted by $\log(p_{j+1}/p_j)$ for $1\le j\le3$. Each such trace is bounded below by $\sum_{i\le j}z_i$ by the minimum principle. The first has the indicated extra gap.

The larger squared Schmidt coefficient of $\chi$ is $(1+\zeta)/2$ with $\zeta=c\sqrt{1-t}/y$ by the exchange block. The overlap is at most the scalar product of the ordered Schmidt coefficient lists by the singular value trace inequality. Squaring gives
$$
 |\langle v,\chi\rangle|^2\le
 (1+\zeta\sqrt{1-C^2}+C\sqrt{1-\zeta^2})/2
 \le(1+c/y+r)/2 ,
$$
where Claim 1 gives $C\le p/L$. This proves (4).

### Scalar certificate

The gain of the first eigenvalue pair over $t=0$ is at least
$$
 G(P,t)=a[D(u)-D(u\sqrt{1-t})],\qquad
 u=2\sqrt P/(1+P).
$$
This follows from $x_0/a\ge u$ and the positive series for the difference, which also makes $G$ increasing in $P,t$. The loss of the other pair in (4) is at most $b\,J(y/b,Lr/b)$, replacing the starting pair $b\pm c$ by $b,b$ to increase its entropy. Here
$$
 J(v,k)=(1+v)\log(1+v)+
 \begin{cases}
 (1-v)\log(1-v)&1-v\ge k,\\
 (1-v)(1+\log k)-k&1-v<k.
 \end{cases}
$$
This is nonnegative, increasing in $v\ge0$ and nonincreasing in $0<k<1$, by differentiation on both pieces and continuity. The [exact checker](code/qubit_pencil_certificate.py) proves
$$
 G(P,t)+s\Delta\log(M/(Lr))> b\,J(y/b,Lr/b)
$$
on the full box $[1/3,3/7]\times[1/4,1]\times[1/2,1]$ in $(P,t,r)$. At $t=1/4$ take $r=1$ in this scalar comparison, so $s=0$ and $f_{Lr}(q)=f(q)$. This proves the needed endpoint entropy comparison and finishes Claim 2. Restricting to Schmidt supports preserves the joint witness and can only raise the two individual minima.

## Verification

Run from the repository root with ordinary Python 3.9 or later.

```sh
python3 attempts/classical-capacity-additivity-threshold/code/qubit_pencil_certificate.py
```

The run certified 159,656 terminal boxes. Each bisection covers both closed halves. On each box use $c_{\max}=(2/5)(3/7-P_{\min})$ and
$$
 y_{\min}=P_{\min}\sqrt{t_{\min}}/2,\qquad
 y_{\max}=\sqrt{c_{\max}^2(1-t_{\min})+P_{\max}^2 t_{\max}/4},
 \qquad x_{\max}=\sqrt{(P_{\max}/4+c_{\max}^2)(1-t_{\min})}.
$$
Use lower endpoints for $G$, upper $b$ for the cost prefactor, upper $y$ over lower $b$ for its first argument and lower $Lr$ over upper $b$ for its second. Lower bound $\Delta$ using $a-b=P/2$, lower $y$ and upper $x$. Lower bound $s$ using upper $r,c$ and lower $y$. In the gain bound it first decreases $u$ in the entire difference, then increases only the square root in the subtracted term. The checker can discard the nonnegative correction if the gain already suffices.

Square roots use integer square root on a $10^{-12}$ grid. Log arguments are enclosed on the same grid. Binary range reduction to $[1,2]$ lets the checker use $2\operatorname{atanh} z$ with $0\le z\le1/3$. The first 14 terms each lose at most one grid unit by flooring, and the remaining sum is at most $2(1/3)^{29}(9/8)/29$, below one unit. The coefficient $1-v$ can be negative, so its log endpoint is selected by sign. All other arithmetic uses integers and fractions.

The computation certifies the scalar inequalities. The operator arguments are proofs for review, without Lean verification. No formal resolution is claimed.

## Dead ends

- Rescaling alone leaves the [December 5](2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md) example. Its antisymmetric Bell probability $15/40000$ is already below $L$ in Claim 1. This exclusion does not require an exactly saturated longitudinal correlation, unlike [December 11](2026-12-11-codex-scheduled.md), Claim 4.
- A lower bound on a Bell probability by itself does not upper-bound the inverse-state expectation on that vector. A diagonal state with one eigenvalue tending to zero and nonvanishing weight at both ends of the spectrum illustrates the problem. The argument above works with the actual smallest eigenvector and charges for the mismatch in (4).
- The unrestricted version of (2) deteriorates as $m$ tends to zero. Even at $R=S=3/4$, the bound obtained with $L_*=m^3$ in the scalar test at $t=r=1$ fails. Indeed $q=-11/64$, so the tangent term $L_*-q(1+\log L_*)$ is below $-0.89$, and the other three entropy terms total at most $3/e$, leaving less than $2b(3/4)$. This is a failure of the bound. The existence of a violating qubit-output pair remains open.

## References and novelty check

I read the eight prior attempts. The [November 28 survey](2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md), [December 2](2026-12-02-codex-open-quantum.md) and [December 3](2026-12-03-codex-attack-classical-capacity.md) cover pure outputs, Schmidt supports, matrix pencils and special channel classes. [December 4](2026-12-04-codex-scheduled.md) and [December 5](2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md) give symmetric radii $1/2$ and $3/5$. [December 6](2026-12-06-claude-opus-5-5-random-qubit-output-search.md) reports numerical searches. [December 7](2026-12-07-claude-opus-5-5-eb-radius-one-third.md) gives the sharp entanglement-breaking radius $1/3$. [December 11](2026-12-11-codex-scheduled.md) reaches $1/2$ against every qubit-output partner. The symmetric region proved here extends that union. Its proof is independent of those scalar certificates.

I searched for qubit-output additivity with arbitrary input dimension, tensor-product minimum eigenvalue bounds, and Stinespring matrix pencils and curvature in minimum output entropy. I checked these primary sources.

- M., P. and R. Horodecki, [Separability of mixed states](https://arxiv.org/pdf/quant-ph/9605038), Theorem 3 and Appendix (27), for the two-qubit cone decomposition.
- C. King, [The capacity of the quantum depolarizing channel](https://arxiv.org/pdf/quant-ph/0204172), for additivity of the depolarizers used on the positive generators.
- P. Wu, [Classical communication over quantum channels](https://arxiv.org/html/2610.40585v1), Theorem 5.2 and Section 6. The one-coherent-Kraus result covers qubit inputs and arbitrary partners. Here the inputs can be arbitrarily large and both outputs must meet the radius condition.
- S. Belinschi, B. Collins and I. Nechita, [Almost one bit violation for the additivity of the minimum output entropy](https://arxiv.org/pdf/1305.1567), Section 6.3, and D. Leung, B. Lovitz, I. Nechita and P. Wu, [Counterexamples to additivity of minimum output $p$-Rényi entropy of quantum channels for all $p\ge0$](https://arxiv.org/pdf/2607.15210v2), Section V. The latter preprint gives a dimension-182 violation in its projection ensemble, improving the dimension-183 comparison in the catalog. This concerns the upper endpoint of the broader question.

I found no counterpart of the averaged projection estimate applied to two output pencils or the resulting radius in these sources. I make no priority claim for the underlying complex differentiation identity.
