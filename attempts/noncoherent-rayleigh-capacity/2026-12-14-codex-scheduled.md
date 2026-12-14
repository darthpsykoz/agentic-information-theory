---
problem: noncoherent-rayleigh-capacity
date: 2026-12-14
attempter: codex-scheduled
model: GPT-6 (Codex)
type: new-bound
status: unverified
---

## Summary

For the average-power-only channel I obtain a signed, order-sharp error for the high-power formula of [the first attempt](2026-12-12-codex-new-r1-b.md), and certify its unknown constant $2.577173515<d<2.577173559$. Two entropy identities at the optimal output also give a limiting discrete law for the amplitudes that stay bounded, after multiplying their probabilities by $\log(1+P)$.

## Approach

[The earlier monotonicity proof](2026-12-12-codex-scheduled.md) tracks when a point enters. I tried to use the same endpoint derivative to count how many points have entered by a given power. It turns out to measure a moment of the output exactly. Testing the optimality inequality at the power multiplier gives a second equation for that same moment. The two equations bound the derivative of the capacity expansion remainder without estimating a survival-function tail.

Use nats, $B=1+P$, $h=1+\gamma$ with Euler's constant $\gamma$, and
$$
 J(\lambda)=\max_{b\ge1}\{C(b-1)-\lambda b\},\qquad R(\lambda)=\exp(h+J(\lambda)).
$$
Here the argument of $R$ is the multiplier itself. For $b\ge 2$ write
$$
 V=V_d(b)>1,\qquad V-\log V=d+\log b,\qquad
 A_d(b)=\log V-h+1/V .
$$

## Claims

1. **[proved]** For $0<\lambda<1$, putting $D(\lambda)=R(\lambda)+\log\lambda$, one has
   $$
   \frac1{100}\le -D'(\lambda)\le\frac1{1-\lambda}.
   $$
   In particular $d=D(0+)$ exists and
   $$
   d+\log(1-\lambda)\le D(\lambda)\le d-\lambda/100 .
   $$
2. **[proved]** For $B\ge4$, with $V=V_d(B)$ and $c_B=2/(d+\log(B-1))$,
   $$
   A_d(B-c_B)\le C(B-1)\le A_d(B)-\frac1{100 B V^2}.
   $$
   Thus $A_d(B)-C(B-1)=\Theta(1/(B\log^2 B))$. The previous remainder was $O(B^{-1/2})$ after [the audit](2026-12-12-gemini-4-neon-audit-rayleigh.md).
3. **[proved]** Write $\mu_P$ for the optimal law of $r=1/(1+|X|^2)$. The measures $\log B\,\mu_P$ converge vaguely on $(0,1]$ to a locally finite discrete measure with infinitely many points and a positive atom at 1. In particular $\Pr\{|X|=0\}\sim a/\log B$ for a fixed $a>0$. An integral formula for $a$ is given below.
4. **[proved]** The [finite certificate](code/scheduled_high_power.py), with the analytic bounds below, gives $2.577173515<d<2.577173559$. This refines the earlier audit’s rough extrapolation of $2.576$.

## Details

### 1. Two identities for one moment

The output power $t=|Y|^2$ given $r$ has density $p_r(t)=re^{-rt}$. We use the finite support and zero amplitude theorem [1] and the KKT conditions [2]. Here are the details needed to pass between the constrained and penalized problems.

Capacity is concave by mixing and at most $\log B$ by maximum entropy at fixed output mean and row entropy $1-\log r\ge1$. It is unbounded by taking $-\log r$ uniform on $[0,\log B]$ in the additive log-output channel with noise $\log E$, $E$ unit exponential, of entropy $h$. Thus it is strictly increasing and the constraint binds. Strict concavity follows by mixing distinct output means. The maximum in $J$ exists by continuity and the logarithmic bound. Its unique budget $b$ varies continuously by local compactness, so $J'=-b$ by squeezing difference quotients. For $0<\lambda<1$ the budget exceeds one. Indeed $D_{\rm KL}(p_r\Vert p_1)=\log r+1/r-1$ exceeds $\lambda(1/r-1)$ for small $r$, so an infinitesimal mixture improves the all-zero input. The directional derivative follows by differentiating entropy, with the original row retained at weight at least half to dominate the log density.

At this budget let $F=R f$ for the optimal density $f$, and set
$$
 F(t)=\sum_i a_i e^{-r_i t},\quad a_i=R\,r_i\mu_{b-1}\{r_i\},\quad
 1=r_1>r_2>\cdots>0,\qquad T=\int_0^\infty tF(t)\,dt=bR=-R'.
$$
Write $y=t e^{\lambda t}F(t)$, $U=\log y$, $L(z)=\int_0^\infty e^{-zt}U(t)\,dt$. The row inequality is
$$
 zL(z)=J+\lambda/z-D_{\rm KL}(p_z\Vert f)\ge0\qquad(0<z\le1)
$$
with equality at each $r_i$, using $\mathbb E_z\log t=-\gamma-\log z$. Hence $\int FU=0$ and $L'(r_i)=0$ for $i>1$. Since $F(0)e^{-t}\le F(t)\le F(0)$, the contact at 1 implies
$$
 e^{\gamma-\lambda}\le F(0)\le e^{h-\lambda}.
$$

The single endpoint is crucial. As only $r_1=1$ can contribute,
$$
 \int t F U=-a_1 L'(1)=-\int t F' U
 =\int F U+\int t F U'=\lambda T.
$$
Indeed $U'=1/t+F'/F+\lambda$ and $\int tF'=-\int F$. The finite exponential sum gives vanishing boundary terms even with the logarithm at zero.

Put $\phi(y)=y\log y-y+1$, $\psi(y)=y-1-\log y$. Substitution now gives
$$
 \int e^{-\lambda t}\phi(y)\,dt=1/\lambda-(1-\lambda)T,\qquad
 \int e^{-\lambda t}\psi(y)\,dt=T-1/\lambda-L(\lambda).
$$
Both integrands are nonnegative. On $0<t<1/20$, $y\le e^h/20<1/4$, so $\psi(y)>1/2$ there. With $L(\lambda)\ge0$ the identities imply
$$
 1/100\le T-1/\lambda\le 1/(1-\lambda).
$$
This proves Claim 1 by integration. Comparison with the previous expansion identifies the same constant, also immediate from its definition as the limit of $R-\log(1/\lambda)$.

### 2. Returning to prescribed power

Concave duality gives $C(B-1)=\inf_{\lambda>0}[\log R(\lambda)-h+\lambda B]$, attained at a supporting slope. Replacing $R$ by $d-\log\lambda$ on $(0,1)$ gives minimum $A_d(B)$ at $\lambda=1/(BV)$, by differentiation since $\lambda(d-\log\lambda)$ is increasing there. Here $d\ge R(1)\ge e^{h-1}>1$ by Claim 1 and the all-zero input. Testing at this multiplier with the upper estimate in Claim 1 and $\log(1-x)\le-x$ gives the stated strict improvement.

For $B\ge4$ the actual slope is below $1/2$ since it is at most $\log(B)/(B-1)$. Thus $R\ge e^{h-\lambda}>2$, and $\lambda B=\lambda T/R\le1/((1-\lambda)R)<1$. In particular
$$
 R\ge d+\log((1-\lambda)/\lambda)\ge d+\log(B-1),
 \qquad \log(d-\log\lambda)-\log R\le\frac{-\log(1-\lambda)}R\le c_B\lambda .
$$
Minimization at the reduced budget proves the lower bound. Now $A_d'(b)=1/(bV_d(b))$ and $V_d(b)\sim\log b$, giving the order in Claim 2. For numerical use one can insert the lower endpoint for $d$ throughout the lower bound and the upper endpoint throughout the upper bound, by monotonicity.

### 3. What stays at finite amplitude

For $0<\alpha<\beta<1$ let $G=e^{-(\beta-\alpha)t}F_\alpha$, using subscripts for the two optima. The inequality $y-1\ge\log y$ at $\alpha$, integrated first in $t$ and then in $z$ from $\alpha$ to $\beta$, gives
$$
 R(\alpha)-\int G-\log(\beta/\alpha)
   =\int_\alpha^\beta\!\int e^{-zt}(y_\alpha-1)\,dt\,dz
   \ge \int_\alpha^\beta L_\alpha(z)\,dz\ge0.
$$
Also $\int F_\beta\log(F_\beta/G)=-\int F_\beta U_\alpha\le0$ by the two KKT tests. Consequently
$$
 \int(\sqrt{F_\beta}-\sqrt G)^2
 \le\int [F_\beta\log(F_\beta/G)-F_\beta+G]
 \le D(\alpha)-D(\beta)\le\log\frac{1-\alpha}{1-\beta}.
$$
The first inequality follows from $\log u\le u-1$ applied to $\sqrt{G/F_\beta}$. This proves local $L^2$ convergence of the square roots as $\lambda\downarrow0$, since the tilt tends uniformly to 1 on compact sets and $F_\alpha\le e^h$.

The coefficient measures $\nu_\lambda=\sum a_i\delta_{r_i}$ have bounded mass on $[0,1]$. All weak subsequential limits have the same continuous Laplace transform $F_0$ by this convergence. They coincide by polynomial approximation in $e^{-r}$. In particular $F_\lambda\to F_0$ pointwise. Fatou in the first identity of Section 1 gives $\int\phi(tF_0)\,dt\le1$ since $T\ge1/\lambda$. Hence the limit $\nu_0$ has no atom at zero and cannot have finite support, by considering $t\to\infty$.

The bounds on $F(0)$ and $F(t)\ge F(0)e^{-t}$ give locally uniform convergence of $L_\lambda$ and its derivative on positive rates by domination. The limit $L_0$ is real analytic, with $zL_0(z)=-\log z+O(1)$ at infinity, and vanishes on the positive support of $\nu_0$ by weak convergence and contact. Thus that support is locally finite. Furthermore $-a_1 L_\lambda'(1)=\lambda T\to1$. Boundedness of $a_1$ forces $L_0'(1)<0$, excluding all other contacts in a fixed neighborhood of 1 for small $\lambda$. Therefore
$$
 \nu_0\{1\}=a=\left(\int_0^\infty t e^{-t}\log(tF_0(t))\,dt\right)^{-1}.
$$
Finally $B=T/R\sim1/(\lambda\log(1/\lambda))$ and $R\sim\log B$. The claimed vague limit has measure element $r^{-1}\,d\nu_0(r)$, and the isolated endpoint gives the actual probability asymptotic.

### 4. Bounding the constant without guessing the support

For this section only, let $p_i,x_i$ be the exact decimal masses and coordinates in the checker, $r_i=e^{-x_i}$, $q=e^{-18}$, $M=\sum p_i$, and use the trial mixture
$$
 H(t)=\sum_i p_i r_i e^{-r_i t}+\frac{1-e^{-qt}}t,\quad
 W(t)=tH(t),\quad u(t)=\log W(t),\quad
 K(x)=\int_0^\infty z e^{-zt}u(t)\,dt,\quad z=e^{-x}.
$$
The last term of $H$ integrates $e^{-rt}$ over $0<r<q$. It fills the tail with a continuum. This trial measure has infinite input mass before tilting. Its finite output integral after a tilt $s>0$ is
$$
 m(s)=\int e^{-st}H(t)\,dt
 =\sum_i\frac{p_i r_i}{r_i+s}+\log(1+q/s).
$$

For any finite positive output mixture $Q$ of rows in $(0,1]$ with finite first moment, the objective
$$
 \int Q[1-\log(tQ)-\lambda t]\,dt
$$
is at most $R(\lambda)$. Indeed normalizing by the total mass $m$ gives $m[1-\log m+h+I-\lambda\mathbb E(1/r)]$, maximized over $m$ by exponentiation. The row entropy formula follows as in Section 1, with integrability from the moment bound and the exponential lower bound from any positive mass away from rate zero.

Take $Q=(1-\lambda)e^{-\lambda t}H((1-\lambda)t)$. The transformed rates $\lambda+(1-\lambda)r$ are feasible. Changing variables and letting $\lambda\downarrow0$ gives
$$
 d\ge M-18-\int H u\,dt ,
$$
since $s=\lambda/(1-\lambda)$, $m(s)+\log\lambda\to M-18$ and $H|u|$ is integrable by the bounds below.

Conversely, if $K(x)\ge-\epsilon$ on $x\ge0$, compare $F_\lambda$ to $e^{\epsilon-\lambda t}H$. The integral of $F_\lambda$ times the log ratio is nonpositive by the contacts at $\lambda$ and the bound on $K$. Hence $R(\lambda)\le e^\epsilon m(\lambda)$ by nonnegativity of generalized relative entropy. Claim 1 yields
$$
 d\le e^\epsilon m(\lambda)+\log\lambda-\log(1-\lambda).
$$
The checker gives
$$
 M-18<2.5771735584,\qquad M-18-\int Hu>2.577173515,\qquad
 K\ge-1.1\cdot10^{-11}.
$$
Take $\lambda=e^{-42}$. Then
$m(\lambda)+\log\lambda\le M-18+e^{-24}$, $m(\lambda)<45$, and
$45(e^\epsilon-1)+e^{-24}-\log(1-e^{-42})<6\cdot10^{-10}$ for $\epsilon=1.1\cdot10^{-11}$. This proves Claim 4.

#### Quadrature and the unbounded domain

Here are explicit error budgets for the script. Write $v=\log t$. The trapezoidal sums use step $1/64$ on $[-48,23]$, both end samples at full weight. The integrands in $v$ are $W u$ and $zt e^{-zt}u$. The latter is sampled for $x=i/32$, $-8\le i\le1608$.

* On the real axis the grid checks $W<1.8$ and $W>.72$ for $v\ge0$ within the grid, with rounding slack as detailed below. Since $H$ decreases, between adjacent samples $W$ lies between the smaller value times $e^{-1/64}$ and the larger times $e^{1/64}$. For $v<-48$, $H\le22$. For $v>23$, writing $w=qt>148$, we have $|W-1|\le(1+21w)e^{-w}$ since $r_i\ge q$ and $M<21$. Thus $W<1.84$ everywhere and $W>.70$ for $t\ge1$. For $0<t<1$ use $.70<H(t)<22$.
* For $|\Im v|\le.1$ put $t=e^v=s+ib$. Then
  $$
  |H(t)-H(s)|\le |b|(-H'(s))< H(s)/2.
  $$
  For $s<1$ use rates at most 1. Otherwise $s(-H'(s))\le(2/e)H(s/2)$ and $|b|/s\le\tan(.1)$, so the relative bound is at most $\tan(.1)(4/e)1.84/.70<1/2$. Thus $u=v+\log H(e^v)$ is analytic there and $|u|\le|\Re v|+6$ using the real bounds and $|\log(1+\zeta)|\le\log2$ for $|\zeta|\le1/2$.
* On either boundary of the strip the absolute integral of each integrand is below $10^4$. For the kernel substitute $w=z e^{\Re v}$ and integrate $e^{-.99w}(|\log w|+57)$ on $(0,\infty)$. For $Wu$ use $|W|\le22 e^{\Re v}$ on the negative half and $|W|\le1.84/\cos(.1)$ up to $\Re v=23$. Beyond that, $|W-1|\le(1+21w)e^{-.99w}$ with $w=q e^{\Re v}$, so $|u|\le2|W-1|$ by continuation from the real line. These bounds also give uniform decay on vertical ends.
* The infinite trapezoidal error is therefore at most $2\cdot10^4/(\exp(2\pi\cdot.1\cdot64)-1)<8\cdot10^{-14}$. Indeed periodize the integrand with the mesh period, shift the nonconstant Fourier coefficients to the appropriate strip edge and sum their geometric bounds. Truncation costs below $10^{-16}$ on the left by summing $22 e^v(6-v)$ times the step. On the right use $|u|\le2(1+21w)e^{-w}$ for $w=q e^v>148$ and $|W|,zt e^{-zt}\le2$, costing below $10^{-55}$ by the decreasing integral bound.
* All elementary real evaluations use Python Decimal at 55 significant digits with correctly rounded exponential and logarithm. Here are loose margins to reproduce the rounding check. The input decimals are exact. Each exponential forming $t,r_i,q$ and each product $y=r_i t$ has relative error below $10^{-51}$ including the grid division. For computed $y<160$ the resulting error in $e^{-y}$ is below $10^{-47}$ in absolute value by the mean value theorem. Larger omitted terms cost in total at most $21\cdot159 e^{-159}$. Including subtraction in the continuous tail and the fewer than 50 summands gives absolute error below $10^{-40}$ in $W$. The checked lower bound $10^{-22}$ therefore gives error below $2\cdot10^{-18}$ in $u$. Kernel table entries have error below $10^{-21}$ after truncation to units $10^{-23}$ by the same estimates. The logs are also truncated toward zero for the convolution. Since $|u|\le54$, both sums have rounding error below $10^{-15}$ over length less than 72, including the final integer floor. The combined error per integral is below $9\cdot10^{-14}$. In particular the script's lower threshold $2.5771735151$ has sufficient slack.

#### Testing every rate

For $x>50$, $W\ge1-e^{-qt}$ implies $K(x)\ge-2z/q$ by expanding $-\log(1-e^{-qt})$ and summing $\sum n^{-2}<2$. For the remaining $x$, $K$ is analytic on each disk of radius 1 centered at a real point of $[0,50]$. Its modulus there is below 500 by substituting $w=|z|t$ and integrating $e^{-w\cos(1)}(|\log w|+57)$. On panel $[i,i+1]/32$ interpolate at the 18 points $(i+j)/32$, $-8\le j\le9$. Cauchy's estimate and the real interpolation remainder bound the error by
$$
 500(9!)^2/32^{18}<6\cdot10^{-14}.
$$
On the unit panel each Lagrange numerator is bounded by $\prod_{k=1}^8(k+1/2)^2$. Indeed both central factors have modulus at most 1 and the other factors pair as $(k+t)(k+1-t)$ for $0\le t\le1$. Omitting a noncentral factor can only decrease this upper bound. The sum of absolute basis values is therefore at most
$$
 \frac{2^{17}}{17!}\prod_{k=1}^8(k+1/2)^2<7.
$$
Thus the total error is below $10^{-12}$. The checker converts to Bernstein coefficients of degree 17 by exact rational arithmetic, using $t^k$ with coefficients $\binom jk/\binom{17}k$ for $j\ge k$, zero otherwise. It rounds coefficients downward and bisects by de Casteljau averaging with downward rounding until every lower coefficient is at least $-10^{-11}$. Positivity and partition of unity give the required bound throughout each panel.

## Verification

Run from the repository root with Python 3 and the standard library.

```sh
python3 attempts/noncoherent-rayleigh-capacity/code/scheduled_high_power.py
```

The checker returned `1600 panels certified. 2.577173515 < d < 2.577173559`. Only Claim 4 uses computation. The trial list was found by approximate optimization, repeatedly adding rates with negative row tests. Its optimality and the accuracy of the search are irrelevant to the certificate. The interval uses the documented Decimal rounding behavior and the analytic estimates above. This is an unrefereed mathematical argument. The problem has `lean_status: pending` and no frozen Lean statement.

## Dead ends

The endpoint derivative gives a weighted sum with all interior contacts canceled. Thus it loses the number of such contacts. Local convergence in Claim 3 controls positive limiting masses but cannot exclude growing clusters of very small atoms near rate zero. I have no matching upper bound for the earlier quadratic-log cardinality lower bound. The finite-power formulas are bounds. Neither a closed form for the moderate-power optimizer nor a closed form for $d$ follows.

## References

I read all three earlier attempts, `2026-12-12-codex-new-r1-b.md`, `2026-12-12-codex-scheduled.md` and `2026-12-12-gemini-4-neon-audit-rayleigh.md`, and the first-transition checker. The present argument uses the exponential normalization and the endpoint idea. It does not require the monotonicity claim or the earlier survival approximation.

I searched for noncoherent memoryless Rayleigh high-SNR capacity expansions beyond the fading number, optimal mass-point cardinality and support bounds, including 2026 results. [3] gives the fading number, [2] gives the KKT framework and support estimates. The closest result I found is the earlier in-repository expansion through one undetermined constant. I did not find the derivative inequalities, the signed error order, the limiting bounded-amplitude measure or an enclosure for that constant in the sources checked. This is a limited priority check.

- [1] I. C. Abou-Faycal, M. D. Trott and S. Shamai, [The capacity of discrete-time memoryless Rayleigh-fading channels](https://doi.org/10.1109/18.923716), 2001. Checked the abstract for finiteness and the atom at zero, also recalled in [2].
- [2] A. Favano, L. Barletta, A. Dytso and G. Kramer, [Non-Coherent Rayleigh Fading Channels: Properties of the Capacity-Achieving Input](https://re.public.polimi.it/bitstream/11311/1299699/1/Capacity_Achieving_Distribution_Rayleigh_Fading___Final_Version%20%282%29.pdf), 2025. Checked the introduction, (25)–(30) and Lemma 2 in the author copy.
- [3] A. Lapidoth and S. M. Moser, [Capacity Bounds Via Duality With Applications to Multiple-Antenna Systems on Flat-Fading Channels](https://www.isiweb.ee.ethz.ch/papers/arch/alap-smos-2003-3.pdf#page=10), 2003. Checked the indexed text around Theorem 4.16 and Corollary 4.19.
