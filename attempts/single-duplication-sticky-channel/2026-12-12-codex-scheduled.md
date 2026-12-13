---
problem: single-duplication-sticky-channel
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The elementary duplication channel has an exact scalar capacity formula up to a threshold $0.116921059105<p_*<0.116921059106$. The optimizer uses **every** positive run length throughout this interval, contrary to the unrestricted elementary-channel assertion in Cheraghchi and Ribeiro [2, Remark 9]. Above the threshold their normalized output bound is strictly loose. For $p_*<p\le 1/3$ the optimizer skips infinitely many lengths. I also bound where the first omission occurs and how fast the capacity gap opens.

## Approach

The [prior attempt](2026-12-12-codex-new-r1-d.md) already disproves finite attainment. I address the remaining capacity and support questions. The moment method from the [geometric channel](../binary-duplication-channel/2026-12-03-codex-attack-duplication.md) suggests mixing geometric sequences. Here the inverse generating function has a square-root singularity. Its competition with a positive pole decides all coefficient signs needed for capacity. To locate omissions in the actual optimizer I also invert the optimality equations on a long initial interval.

Use nats, $a=1-p$, $d=1+p$, $w(z)=az+pz^2$, $A=a^2/(4p)$ and
$$
v(z)=\frac a{2p}(\sqrt{1+z/A}-1).
$$
Thus $v$ is the inverse of $w$ at zero. Let $F(u)=1/[-\ln(1-u)]$ on $(0,1)$ and zero for $u\ge1$. Set
$$
K(u)=F(u)-F(u/p)-F(u/a),\qquad
h_s=\int_0^1 (1-v(1-u)^s)K(u)\frac{du}{u},\qquad m_s=e^{-h_s}.
$$
Define $\rho$ by $\sum_{s\ge1}m_s\rho^s=1$, $Q_s=m_s\rho^s$, $U=-d\ln\rho$ and $c=(\ln2)C_{\mathrm{dup},1}(p)$. A distribution symbol with argument $z$ denotes its probability generating function.

## Claims

1. **[proved]** The normalized Cheraghchi–Ribeiro output $Q$ is attainable exactly when $A\ge R:=w(1/\rho)$, equivalently $\rho\ge q_0(p):=2(1+\sqrt2)p/a$. This holds precisely for $0<p\le p_*$, with a unique equality point. For $0<p\le p_*$, $c=U$, the unique input optimizer has generating function $Q(v(z))$, and its masses are positive and $\Theta_p(R^{-n}/\sqrt n)$. At every $p>p_*$ one has $c<U$.
2. **[proved]** For $p_*<p\le1/3$ the unique optimizer has infinitely many zeros and infinitely many positive masses.
3. **[proved]** As $p\downarrow p_*$ from above put $\delta=\ln(R/A)$, $L=\ln(1/\delta)$ and $M=L/\delta$. Then $\delta=\Theta(p-p_*)$. The first negative coefficient of $Q(v(z))$ has index $(L+\ln L+O(1))/\delta$. The first zero of the **true** optimal input has index $\Theta(M)$. With $\Delta=U-c$ and evaluation at $p_*$ indicated by a subscript $*$,
   $$
   2\ln\frac{A_*}{w_*(1/\sqrt{\rho_*})}
   \le\liminf\frac{\ln(1/\Delta)}M
   \le\limsup\frac{\ln(1/\Delta)}M
   \le 2\ln\frac{A_*}{|w_*(-1/\sqrt{\rho_*})|}.
   $$
   In particular $\Delta$ vanishes faster than every power of $p-p_*$.
4. **[proved]** The threshold lies in the interval in the summary and $0.740562685327<C_{\mathrm{dup},1}(1/10)<0.740562685328$ bits per input bit. Only these brackets use computer assistance.

## Details

### 1. Entropy, inversion and threshold

**Positive moments.** The function $uF(u)$ decreases (differentiate, or expand $-\ln(1-u)/u$). Hence $F(u/p)\le p F(u)$ and similarly for $a$, giving $K\ge0$. At zero $K=1/2+O_p(u)$ since $F(u)=1/u-1/2+O(u)$. Also
$$
\int_0^1 K(u)\,du=H_b(p)=-p\ln p-a\ln a.
$$
Indeed cut all three integrals off at $\epsilon$, substitute in the last two, and use the same expansion on the intervals from $\epsilon$ to $\epsilon/p,\epsilon/a$.

Write $W_n$ for the row $n+\mathrm{Bin}(n,p)$. Then
$$
H(W_n)=\int_0^1[1-(1-u)^n]K(u)\frac{du}{u}=E_{W_n} h_S. \tag{1}
$$
For the first equality, use
$\ln(n!)=\int_0^1[nu-1+(1-u)^n]F(u)\,du/u$
(by successive differences and Frullani's integral). Subtract $\ln(n!)$ from $nH_b(p)$ and add the two expected log factorials of the binomial count and its complement. Changing variables to $pu,au$ in those integrals gives (1) using $\int K=H_b(p)$. The second equality uses $w(v(1-u))=1-u$. In [2, (32)–(35)] the combined integrand for $g(s)$ is the signed sum of the three factorial terms with $nu$ replaced by $su/d$ and $(1-u)^n$ by $v(1-u)^s$, taking signs $+,-,-$ inside that sum and scaling $u$ by $1,p,a$, respectively. The same change of variables gives $h_s=sH_b(p)/d-g(s)$ in their notation.

Cut the measure $K(u)du/u$ off below $\epsilon$ and take the product of $v(1-u)$ over a Poisson point process with this finite intensity. Its $s$th moment is the truncated $m_s$ by the Poisson series. Compactness on $[0,1]$ gives a limiting random variable $T$ with $E T^s=m_s$. Moreover
$$
h_s=\tfrac12\ln s+O_p(1).
$$
Indeed replacing $K$ by $1/2$ costs $O_p(1)$, and $u/d\le1-v(1-u)\le u$ sandwiches the remaining integral between half the harmonic sum and that quantity minus $(\ln d)/2$. All estimates are uniform on compact interior parameter intervals. Thus the normalizer has a unique root in $(0,1)$, varying continuously by dominated convergence.

For any finite-mean input $P$, (1) gives $D(W_n\|Q)=Un$ and
$$
U-\frac{I_P}{E_P n}=\frac{D(PW\|Q)}{E_P n}. \tag{2}
$$
All entropies are finite by the mean bound. I use [the prior attempt, Claim 1 and its proof](2026-12-12-codex-new-r1-d.md) for existence, uniqueness, $P_n^*\le e^{-cn}$, strict positivity of $Y=P^*W$, and $D(W_n\|Y)\le cn$ with equality on active lengths. Its strict gain proof also follows immediately by adding length $2N+1$ to a law supported up to $N$ with probability $\epsilon$. The disjoint outputs add flag entropy $H_b(\epsilon)>\epsilon(2N+1)\ln2$ for small $\epsilon$, exceeding the rate cost. Thus support is always infinite. By (2), exactness is equivalent to realizing $Q$.

**All inverse coefficients.** Write $B_n=[z^n]Q(v(z))$ for $n\ge1$. Put $b=a\rho T/(2p)$, $b_0=a\rho/(2p)$, $D_b=b^2/(1+2b)$ and $J_b=2(1+b)/(1+2b)$. Then $D_{b_0}=A/R$. Mixing the following identity at $x=z/A$ gives the inverse (subtract one for the constant term).
$$
\frac1{1+b-b\sqrt{1+x}}
=\frac{J_b}{1-D_b x}-\frac1{1+b+b\sqrt{1+x}}.
$$
Hence
$$
A^n B_n=E[J_bD_b^n]+(-1)^{n+1}E C_n(b),\qquad
C_n(b)=[x^n]\frac1{1+b+b\sqrt{1-x}}. \tag{3}
$$
Since $T^2D_{b_0}\le D_b\le T D_{b_0}$, the first term lies between $m_{2n}D_{b_0}^n$ and $2m_nD_{b_0}^n$.

Let $f(x)=1-\sqrt{1-x}$ and $t=2b/(1+2b)$. The second generating function in (3) is $(1-t)\sum_{k\ge0}(t f(x)/2)^k$ by geometric expansion. Thus for $n\ge1$, bounding each weight $(1-t)(t/2)^k$ for $k\ge1$ by $1/4$ and summing the coefficients of $f^k$ gives
$$
0\le C_n(b)\le\tfrac14 [x^n](1-x)^{-1/2}\le\frac1{4\sqrt n}.
$$
The last inequality follows by induction. In fact $E C_n(b)=\Theta_p(n^{-3/2})$. The coefficients of $f$ form a probability law with masses $\Theta(n^{-3/2})$ by the binomial formula and Stirling. The $k=1$ term gives the lower bound, and in the $k$-fold convolution at least one summand is $\ge n/k$, giving an upper bound $O(k^{5/2}n^{-3/2})$ by conditioning on the other summands and summing over the distinguished index. The geometric weights are summable with that factor. Uniformity on compact intervals follows from $E b=b_0 m_1$ bounded away from zero and bounded $b_0$.

For $D_{b_0}\ge1$, we have $q_0\le\rho<1$, hence $p<3-2\sqrt2$. By (1) and monotonicity $h_{2n}\le H(W_{2n})$. Adding independent uniform jitter on $[0,1]$ and using Gaussian maximal entropy gives
$$
m_{2n}\ge[2\pi e(2npa+1/12)]^{-1/2}>1/(4\sqrt n).
$$
Thus every coefficient is positive, including at the boundary, and (3) gives the asserted tail. Since $R>1$, the series converges beyond one, and substitution of $w$ recovers $Q$ as formal series, hence also total mass one. For $D_{b_0}<1$ all sufficiently large even coefficients are negative, ruling out attainment.

**Unique crossing.** For $0<p<3-2\sqrt2$ consider $Z(p)=\sum_{s\ge1}q_0^s m_s$. Each term is strictly increasing. To see this, $v(1-u)$ increases with $p$ by implicit differentiation, so only positive variation of $K$ can increase $h_s$. Put $G(t)=t^2/((1-t)\ln^2(1-t))$. It increases on $(0,1)$ since for $y=-\ln(1-t)$ it is $(2\sinh(y/2)/y)^2$. The derivative of $F(u/r)$ in $r>u$ is $G(u/r)/u$. Thus for $u<p<a$ the derivative of $K$ in $p$ is nonpositive. For $p<u<a$ it is positive, with integral over that interval
$$
\int_{p/a}^1 -tF'(t)\,dt
=(p/a)F(p/a)+\int_{p/a}^1 F(t)\,dt
\le 1+\ln(a/p).
$$
For $u>a$ it is zero. These derivative bounds integrate over parameter intervals. Indeed $F(u/r)$ is absolutely continuous through $r=u$ by monotonicity and the improper fundamental theorem there, and near $u=0$ the derivative difference is uniformly $O(u)$ on compact parameter intervals by $G(t)=1+O(t^2)$. This proves local $L^1(du)$ Lipschitz continuity of $K$. The kernel $(1-v(1-u)^s)/u$ is at most $s$ with parameter derivative $O(s)$ locally by implicit differentiation. Consequently $h_s$ is locally Lipschitz with constant $O(s)$ and almost everywhere
$$
h_s'\le s(1+\ln(a/p))<s/(pa)=s(\ln q_0)'.
$$
The strict margin follows from $\ln(a/p)<a/p-1$. Thus $Z$ increases from zero to infinity (use $m_s\asymp s^{-1/2}$ at the upper endpoint), proving the unique crossing. Near it $Z-1$ on the right is comparable to $p-p_*$ by the strict margin for $s=1$ and the locally summable Lipschitz bounds. The derivative of $\sum m_s q^s$ in $q$ is locally bounded above and away from zero there. Hence $q_0-\rho\asymp p-p_*$ and so is $\delta$ since $w(1/q_0)=A$.

### 2. Infinitely many omissions

Suppose every $n\ge N$ is active. Put $r=e^{-c/d}$ and $\ell_s=\ln(Y_s/(m_s r^s))$. By (1) and optimality $E_{W_n}\ell_S=0$ for $n\ge N$. Also $\ell_s=O(s^2)$ since for $n$ nearest $s/d$, $W_n(s)\gtrsim_p n^{-1/2}$ by Stirling for large $s$, while $E_{W_n}[-\ln Y_S]\le cn+H(W_n)$. The linear functional
$$
\mathcal L(g)=\sum_{s\ge1}\ell_s[z^s]g(z)
$$
is continuous for convergence with four derivatives on the closed unit disk by four integrations by parts on the circle. It annihilates $w^N$ times any polynomial in $w$.

For $p<1/3$, $w$ is injective on a slightly larger closed disk since distinct preimages sum to $-a/p$. Thus for $s\ge N$ the function $v(y)^s/y^N$ is analytic on a neighborhood of the image of that larger disk (remove the singularity at zero). By Runge approximation on this compact set with connected complement it is a uniform limit of polynomials. Composing with $w$, multiplying by $w^N$ and using Cauchy estimates proves $\ell_s=0$ for $s\ge N$.

At $p=1/3$ the map is still injective on the closed unit disk, with Jordan image boundary, and $1+3w(z)=(1+z)^2$. For $0<t<1$ and $s\ge N$ use
$$
g_t(y)=(1+3ty)^5(\sqrt{1+3ty}-1)^s/y^N.
$$
This is analytic near the image since $1+3ty$ avoids the nonpositive real axis there. Runge approximation also works with derivatives on this image. For example, enclose the image in a large closed rectangle truncated to exclude the slit $(-\infty,-1/(3t)]$ by a thin open strip extending in from the left edge. The resulting compact set has connected complement and contains the image in its interior, so uniform approximation there suffices by Cauchy estimates. Thus $\mathcal L(w^N g_t(w))=0$. As $t\uparrow1$ these functions converge with four derivatives to $(1+z)^{10}z^s$. Expand the numerator in powers of $1+3tw$ with exponents $\ge5$ to see continuity of all four derivatives even at the cusp. Hence $\sum_{j=0}^{10}\binom{10}j\ell_{s+j}=0$ for $s\ge N$, so $\ell_s=(-1)^s P(s)$ there for a polynomial $P$. The bound $Y_s\le1$ on both parities and $\ln m_s=O(\ln s)$ force $\deg P\le1$ unless $P=0$.

In fact $P=0$. Otherwise the tails of $Y$ on the two parities have the form $m_s r_\pm^s e^{\pm\alpha}$ with $r_\pm=r e^{\pm\beta}$ and $(\alpha,\beta)\ne(0,0)$. Let $B=1/\max r_\pm$, which exceeds one by the exponential input envelope and $S\le2n$. As $x\uparrow B$, $Y(-x)$ diverges in magnitude. For distinct rates only the dominant parity diverges. For equal rates the difference of the unweighted parity sums stays bounded by the alternating series test since $m_s$ decreases, while their sum diverges. But $Y(z)=P^*(w(z))$ and the input series converges up to every positive argument below $w(B)$ by nonnegative summation. Since $|w(-B)|<w(B)$ this is impossible.

Thus for all $p$ under consideration $Y(z)=\sum_{s\ge1}m_s(rz)^s+E(z)$ for some polynomial $E$. With $B=1/r$ we again have convergence of $P^*$ inside $w(B)$, and $w(B)>R>A$ since $c<U$. Define the analytic continuation of $Y$ on the plane cut along $[B,\infty)$ using $E[rzT/(1-rzT)]$ plus the polynomial. Along the real interval $(-a/p-B,B)$, $-A\le w(z)<w(B)$, hence this continuation agrees with $P^*(w(z))$ by real analyticity. It must therefore be invariant under $z\mapsto-a/p-z$. This contradicts divergence at $B$ and finiteness at its reflection.

### 3. Quantitative onset

All estimates here are uniform for $p$ just above $p_*$. In particular $A>1$ and $R>A$. Equation (3) compares a positive term of order $e^{-\delta n}/\sqrt n$ with an alternating term of magnitude comparable to $n^{-3/2}$. On even indices their ratio is comparable to $n e^{-\delta n}$. Each fixed coefficient stays positive by continuity. For a sufficiently large fixed $K_0$ the ratio exceeds two from a sufficiently large fixed index through $(L+\ln L-K_0)/\delta$, and falls below $1/2$ beyond $(L+\ln L+K_0)/\delta$. This follows by unimodality and substitution at both endpoints. Consequently the first negative index $n_0$ is as claimed. Choose an even $j$ just beyond the latter endpoint, so $j\sim M$ and
$$
-B_j\gtrsim A^{-j}j^{-3/2}. \tag{4}
$$

**Upper bound on the gap.** The signed input $B$ sums to one and maps to $Q$ by absolute convergence. Remove its negative part $B^-$ and normalize the positive part. For the norm $\|Z\|_Q^2=\sum Z_s^2/Q_s$,
$$
\|W_n\|_Q\lesssim n^{1/4}\sum_s W_n(s)\rho^{-s/2}
=n^{1/4}w(1/\sqrt\rho)^n.
$$
Here $s\le2n$ and $m_s\gtrsim 1/\sqrt s$. Since $B_n^-\lesssim A^{-n}$ and $w(1/\sqrt{\rho})/A$ stays strictly below one, the output change in this norm is $O(n_0^{1/4}(w(1/\sqrt\rho)/A)^{n_0})$ by summing from $n_0$ and using $\|Q\|_Q=1$ for normalization. Apply $D\le\chi^2$ and (2). This gives the stated liminf.

**Lower bound on the gap.** Let $u=1/\sqrt\rho$ and $t=au-pu^2$. At the threshold $u<1/\rho=a/[2p(1+\sqrt2)]<a/(2p)$, so $0<t<A$ locally and $v(-t)=-u$. The absolute Taylor coefficients of $v$ sum with weights $t^k$ to $u$ by the alternating square-root series. Thus
$$
|[z^j]v(z)^s|\le t^{-j}u^s.
$$
Since $P_j^*\ge0$, (4) implies
$$
(t/A)^j j^{-3/2}\lesssim \sum_{s\le j}u^s|Y_s-Q_s|
\lesssim \sqrt{j\Delta}+u^j\Delta .
$$
For the last step write $Y-Q=2\sqrt Q(\sqrt Y-\sqrt Q)+(\sqrt Y-\sqrt Q)^2$ componentwise, use $\sum u^{2s}Q_s\le j$ up to $j$, and $\sum(\sqrt Y-\sqrt Q)^2\le D(Y\|Q)=\Delta E_{P^*}n=O(\Delta)$ by the envelope and the uniform positive rate from lengths 1 and 3. Since $tu/A<1$ at the threshold ($t u<w(u^2)=A$), either term gives $\Delta\gtrsim (t/A)^{2j}j^{-4}$. This proves the limsup.

**Actual support.** The upper bound on $\Delta$ implies $\|Y-Q\|_1\le e^{-\gamma M}$ for some $\gamma>0$ by Pinsker. The inverse coefficient estimate just used gives $|P_n^*-B_n|\le C^n e^{-\gamma M}$ for fixed $C>1$. For $n\le M/2$ we have $B_n\gtrsim A^{-n}e^{-\delta n}/\sqrt n$ by the ratio estimate and fixed-index positivity. This proves positivity through a small fixed multiple of $M$.

Conversely, suppose lengths through $N$ are active. For $\ell_s$ from §2 (uniformly $O(s^2)$), expand $z^s=v(w(z))^s$. For a fixed $1<\tau<\inf A$ the absolute Taylor coefficients of $v(y)^s$ at radius $\tau$ sum to $|v(-\tau)|^s$. Applying $\mathcal L$ term by term is valid since $|\mathcal L(w^k)|\lesssim k^2$ and the same bound holds with absolute values inside the functional. The first $N$ terms vanish, giving
$$
|\ell_s|\lesssim (N+1)^2 \tau^{-N}|v(-\tau)|^s .
$$
Also $|\ln(r/\rho)|=\Delta/d$. For $s\le j\sim M$ the latter error in log mass is $O(j\Delta)$. To avoid amplifying this error, invert the sequence $m_s r^s$ directly. Formula (3) still holds with $\rho$ replaced by $r$, and $\ln(w(1/r)/A)=\delta+O(\Delta)$. Since $j\Delta=o(1)$, (4) holds for that inverse too, taking $K_0$ large enough for the uniform bounds. For $N=\lceil K M\rceil$ with $K$ sufficiently large, the displayed estimate makes all $|\ell_s|$, $s\le j$, smaller than $e^{-Hj}$ for any prescribed fixed $H$ by choosing $K$ accordingly. Therefore $|Y_s-m_s r^s|\le 2e^{-Hj}$ there. The inverse coefficient bound costs at most $jC^j$ and cannot restore nonnegativity at $j$ for large enough $H$. This proves the upper bound on the first omission.

### 4. Certified brackets

The [checker](code/elementary_threshold.py) evaluates $\sum m_s q^s-1$ for $q=q_0(p)$ at the two threshold endpoints, and for $q=2^{-C/d}$ at the two proposed bit rates for $p=1/10$. The signs in increasing endpoint order are $-,+$ and $+,-$, respectively. Monotonicity in §1 proves the brackets.

Here are the truncation details. Compute the first 64 exponents using the degree-200 Taylor polynomials of $v(1-u)^s$ at $u=0$. The square root gives $v(1-u)=1-\sum_{j\ge1} b_j u^j$ with $b_1=1/d$ and $b_j/b_{j-1}=(4p/d^2)(2j-3)/(2j)$. The quadratic equation gives the recurrence for consecutive powers. At all three parameters $p\le1/8$, so $8p/d^2<1$ and the sum of absolute coefficients at radius two is $2-v(-1)=2+2/(a+\sqrt{a^2-4p})<4$ for the first power. Hence the error in $h_s$ is at most $4^s 2^{-200}$ since $\int K=H_b(p)<1$. The remaining series after 64 terms is bounded by $q^{65}/(1-q)$.

For monomial $u^j$ integrate against $K(u)du/u$. For $j=1$ use the entropy identity. For $j\ge2$ substitution and Frullani give
$$
(1-p^j-a^j)\sum_{i=1}^{j-1}(-1)^{i+1}\binom{j-1}i\ln(i+1).
$$
All interval operations round outward to multiples of $2^{-576}$. After binary reduction of logarithms to arguments in $[1,2]$ the atanh series through degree 399 has remainder at most $3\cdot3^{-401}<2^{-576}$. For $0\le x<m=2^{100}$ use $(1-x/m)^m\le e^{-x}\le(1+x/m)^{-m}$. The square root of two uses integer square root and one upward unit.

## Verification

Run from the repository root with standard Python 3.10 or newer.

```bash
python3 -B attempts/single-duplication-sticky-channel/code/elementary_threshold.py
```

The four residual intervals in order, scaled by $10^{16}$ and widened to integers, were $[-64446,-57940]$, $[132146,138652]$, $[6765,8566]$, and $[-7356,-5555]$. As a separate implementation check the first 32 lifted row expectations at $p=1/10$ agreed with direct binomial entropy to within $10^{-18}$. These finite comparisons do not establish the analytic identities or infinite support claims. The problem has Lean status pending and no paired statement was found. This is an unrefereed mathematical attempt.

## Dead ends

Adding a rare longer run rules out finite support but says nothing about individual omitted lengths. Positivity from continuity at $p=0$ for each fixed length gives no common parameter range. Even a negative inverse coefficient by itself only rules out a candidate output. For the true optimizer the key extra step is inversion of the log optimality conditions. For $p>1/3$ the quadratic identifies two distinct points inside the unit disk, so differences of evaluations at such points already annihilate all polynomials in $w$. The argument forcing an eventually fixed log profile breaks down. The support pattern there and a capacity formula above $p_*$ remain open here.

## References

- Prior attempt [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), including the source correction about finite support. Related geometric-channel methods in [2026-12-03-codex-attack-duplication.md](../binary-duplication-channel/2026-12-03-codex-attack-duplication.md) and [2026-12-03-codex-scheduled.md](../binary-duplication-channel/2026-12-03-codex-scheduled.md) motivated the moment representation and the comparison of the inverse and capacity gaps. Their geometric run transition has a fractional linear inverse. Here it is quadratic before inversion, giving a different threshold and a square-root contribution of order $n^{-3/2}$.
- [1] M. Mitzenmacher, [Capacity Bounds for Sticky Channels](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf), IEEE Trans. Inf. Theory, 2008, §§II–V. The conjecture on p. 75 concerns numerical accuracy.
- [2] M. Cheraghchi and J. Ribeiro, [Sharp Analytical Capacity Upper Bounds for Sticky and Related Channels](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels), IEEE Trans. Inf. Theory, 2019, published Remark 9 and §IV, also [preprint §4, Table 2](https://arxiv.org/pdf/1806.06218). Their upper bound at $p=0.1$ is displayed as 0.7406 against a lower bound of 0.7405. The output family and row equalities are theirs. Setting their normalizing multiplier to one gives (2). The new step here is a proof of realizability up to a sharp cutoff. In particular the elementary-channel assertion in Remark 9 cannot hold without a parameter restriction.
- [3] M. Kovačević, [Exact Capacity Results for Sticky Channels](https://arxiv.org/pdf/2607.28281), and C. Bouette et al., [Capacity of Additive-Noise Sticky Channels](https://arxiv.org/pdf/2608.01433), 2026. The zero-error families and the independent whole-run additive-noise model do not give the above Bernoulli per-bit result.

I checked the primary sources above and searched for “elementary duplication channel exact capacity full support”, “sticky channel capacity elementary duplication full support optimal input distribution tail” and “sticky channels capacity exact elementary duplication Bernoulli replication”. I found no prior threshold or omission bounds for this channel in those sources. This is a limited novelty check.
