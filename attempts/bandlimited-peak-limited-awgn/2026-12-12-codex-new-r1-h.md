---
problem: bandlimited-peak-limited-awgn
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get finite-dimensional formulas with explicit vanishing errors for the operational capacity and its high-SNR constant. In particular the odd-period volume factors of Peleg and Shamai converge to the general waveform power factor under the duration convention below. I have no certified decimal for their conjectured $0.1785$.

## Approach

Use a positive bandlimited partition of unity to fit arbitrary sample blocks into slightly longer periods. Control the resulting colored noise by its smallest eigenvalue and trace. For the high-SNR limit, record only coarse quantizations of the noise on an oversampling grid and bound the volume left conditional on that record.

Use time $u=2Wt$, amplitude unit $A$, and natural logs. Write $\rho=A^2/(N_0W)$, $\sigma=\rho^{-1/2}$. Signals are real $L^2(\mathbb R)$, supported in frequency on $[-1/2,1/2]$, with global supremum at most one. A duration $T$ code has energy outside $[0,T]$ uniformly $o(T)$ along the code sequence. Use vanishing maximal error, rate $\log M/T$ for $M$ messages, and white noise of intensity $\sigma^2$ in these units. Allow whole-line observation. The proof also works with observation on $[0,T]$ alone.

For a compact $d$-dimensional input set $S$, let $J(S)=\sup I(X;X+\sigma G_d)$ over laws on $S$, with independent standard normal $G_d$. For odd $m$, let $P_m$ consist of the $m$ integer samples over one period of real period-$m$ trigonometric polynomials of degree at most $(m-1)/2$ and supremum at most one. Put
$$
j_m=J(P_m)/m,\qquad v_m=m^{-1}\log\operatorname{vol}_m P_m,\qquad
h_\sigma=\tfrac12\log(2\pi e\sigma^2).
$$

## Claims

1. **[proved]** The operational rate $F=f(\rho)\log(2)/2$ satisfies $|F-j_m|\le E_m(\sigma)$ for odd $m\ge1025$, where
   $$
   p=\lceil\log m\rceil,\quad g=\lceil\sqrt{mp}\rceil,\quad n=m-6g,\quad
   L=n+2g,\quad D=m/L,\quad \epsilon=16\sqrt n\,\pi^{-2p},
   $$
   $$
   E_m(\sigma)=\frac{6g}{m}\,\frac{\log(1+\rho)}2+
   \ell,\qquad \ell=\tfrac12\log D-\log(1-\epsilon).
   $$
2. **[proved]** $v=\lim_{m\to\infty,\ m\ {\rm odd}}v_m$ exists and
   $$
   c=\frac{2v-\log(2\pi e)}{\log 2},\qquad
   0\le F+h_\sigma-v\le R(\sigma)=O(\sigma\sqrt{\log(1/\sigma)})
   $$
   for $0<\sigma\le1/4$. With $R$ specified below, $|v_m-v|\le E_m(1/m)+R(1/m)$, of order at most $(\log m)^{3/2}/\sqrt m$.

## Details

**1. Sample blocks and converse.** Let $K_n$ be the closure of feasible waveform samples at $0,\ldots,n-1$ without a duration restriction. It is convex, lies in the cube $[-1,1]^n$, and contains the Euclidean unit ball by orthonormal sinc interpolation and Cauchy–Schwarz in frequency. Here $\operatorname{sinc} t=\sin(\pi t)/(\pi t)$. Also $P_m\subset K_m$ by multiplying a periodic signal by $\operatorname{sinc}(u/R)$ for $R\ge m$, then taking $R\to\infty$. The spectral margin is $1/(2m)$.

Write $C_n=J(K_n)$, $B=\frac12\log(1+\rho)$. Splitting outputs and using independent noise gives subadditivity, so $H=\lim C_n/n=\inf C_n/n\le B$ by Gaussian maximal entropy. Shifted integer sinc translates form an orthonormal basis of the band by Fourier series. Thus the whole observation reduces to samples of the signal plus iid Gaussian noise for any fixed shift. Averaging the shift over $[0,1]$ gives a shift with mean out-of-interval sample energy $o(T)$ over messages, by integration. Those coordinates add at most $o(T)/(2\sigma^2)$ information by comparison with pure noise (also conditionally on the inside outputs). The consecutive inside coordinates give at most $C_{T+O(1)}$ with the index rounded to the actual count. Fano gives $F\le H$.

**Fitting blocks.** Set $a=1/g$ and normalize $k(u)\propto\operatorname{sinc}^{2p}(au)$ to integral one. Its bandwidth is $p/g\le(D-1)/2$ since $g^2\ge mp$. Its mass outside $[-g,g]$ is at most $8\pi^{-2p}$. Indeed in the variable $z=au$ the denominator is at least $1/(2p)$ by restricting to $|z|\le1/(2p)$ and using $(1-\pi^2/(24p^2))^{2p}\ge1/2$. The tail integral is at most $2\pi^{-2p}/(2p-1)$. The stated range ensures $n>0$, $\epsilon<1$.

Convolve the indicators of $[iL,(i+1)L)$ with $k$ to obtain weights $w_i$ summing to one. For any odd $b\ge1$, choose $b$ feasible signals $x_i$ and repeat the list with period $b$. Form
$$
y(Du)=\sum_{i\in\mathbb Z}w_i(u)x_i(u-iL-g).
$$
This is peak feasible, period $bm$, and bandlimited to $1/2$ after dilation. Indeed each product before dilation has bandwidth at most $1/2+p/g$, and the sum converges locally uniformly and distributionally by the integrable tails and partition bound. Oddness excludes a Nyquist endpoint mode. At $u=iL+g+j$, $0\le j<n$, the error from $x_i(j)$ is at most $16\pi^{-2p}$ since the other weights total at most the tail mass.

Let $A_b$ evaluate the periodic interpolant from its $bm$ integer samples at these $bn$ dilated points for $0\le i<b$. Then
$$
A_bP_{bm}\supset (1-\epsilon)K_n^b.
$$
Indeed in each block the error lies in $\epsilon K_n$ by the unit ball inclusion. Taking closures gives $K_n^b\subset A_bP_{bm}+\epsilon K_n^b$, and subtracting support functions proves the inclusion. The same argument with just $w_0 x_0(\cdot-g)$ gives the single-block inclusion in the closure of attainable dilated samples for nonperiodic duration $m$. These signals are $L^2$ and have exterior energy at most $D\int |u|k(u)\,du=O(Dgp)=o(m)$ by $w_0^2\le w_0$, integrating leakage of the translated interval, and the same tail estimate with weight $|z|$.

**Noise and coding.** In the periodic experiment the evaluation noise has covariance $\sigma^2 Q$ with $Q=A_bA_b^\top$. The diagonal of $Q$ is one by the unitary Fourier basis. On the full $bL$-point grid of spacing $D$, the Gram matrix is the sum of Fourier column outer products over $bm$ consecutive modes, divided by $bm$. Keeping $bL$ consecutive modes gives $I/D$, hence $Q\succeq I/D$ by restriction. The nonperiodic sinc measurements at spacing $D$ likewise have unit diagonal and Gram matrix at least $I/D$ by restricting the frequency integral to $[-1/(2D),1/(2D)]$.

For $d=bn$ coordinates take independent near-optimal $K_n$ blocks, scaled by $s=1-\epsilon$. Output entropy with this noise is at least that for isotropic noise $\sigma^2 I/D$, since adding independent noise increases entropy. With $X$ the unscaled vector, factoring out $s$ and adding independent noise gives
$$
h(sX+\sigma G_d/\sqrt D)\ge d\log s+h(X+\sigma G_d/\sqrt D)
\ge h(X+\sigma G_d)+d\log s-\tfrac d2\log D.
$$
The second step uses data processing from the smaller noise to the larger. Noise entropy itself is at most $dh_\sigma$ by the diagonal. Thus
$$
C_{bm}\ge J(P_{bm})\ge b(C_n-n\ell).
$$
Here finite input laws suffice by weak approximation and dominated convergence for bounded Gaussian mixtures, so one can lift each point separately. Letting odd $b$ grow gives $H\ge(C_n-n\ell)/m$. Taking $b=1$ and using $J(P_m)\le C_n+(m-n)B$ now gives $|j_m-H|\le E_m$.

For operational achievability the nonperiodic experiment has the same lower bound $C_n-n\ell$ up to an arbitrarily small approximation error. To justify coding in a single growing block, whiten the noise and optimize over a finite attainable alphabet giving this bound within one nat. Whitened means have norms at most $\sqrt{Dn}/\sigma$. For the optimal mixture $q$, the information density $\log(p_x(Y)/q(Y))$ has conditional mean equal to the alphabet capacity at every used point by differentiating mutual information along mass transfers. Its gradient in $Y$ is the mean vector for $x$ minus the posterior mean, bounded by $2\sqrt{Dn}/\sigma$. Gaussian Poincaré therefore gives variance $O_\sigma(n)$ including the random input. At any fixed positive rate backoff, iid random coding with a threshold halfway between log code size and capacity has vanishing miss probability by Chebyshev. Each independent competitor crosses with probability at most the exponential of minus the threshold by the likelihood ratio identity. Expurgate half the messages for maximal error. For interval-only observation simulate exterior pure noise. Under coupling to the full experiment the whitened observation changes by $o(\sqrt n)$ uniformly, since the whitened measurement functions times $\sigma$ are orthonormal. All scores change by $o(n)$, absorbed in both threshold margins. Fix the simulation randomness for average error before expurgation. Thus $F\ge H$ as $n/m\to1$ (intermediate durations can be padded), proving Claim 1.

**2. Uniform entropy estimate.** For $0<\sigma\le1/4$ put $q=\lceil1/\sigma\rceil$, $\tau=\sigma\sqrt{8\log(1/\sigma)}$, $r=\sigma^4$, and
$$
R(\sigma)=\log\frac{1+\tau}{1-\pi/(2q)}
+q\left(\log\frac{1+r}{1-r}+\frac{2r}{1-r}\log(1/r)\right).
$$
For every odd $m$,
$$
v_m\le j_m+h_\sigma\le v_m+R(\sigma).
$$
The lower bound uses uniform input and entropy increase. For the upper bound interpolate the noise vector periodically and record its values on the $qm$ equally spaced grid rounded to multiples of $2\tau$. Each evaluation has variance $\sigma^2$ by the same Fourier calculation. Its integer index $Z$ satisfies $\Pr(|Z|\ge k)\le2r^{(2k-1)^2}$ for $k\ge1$. Comparing to the law proportional to $r^{|k|}$ bounds its entropy by the parenthesis in $R$. Subadditivity suffices despite dependence.

Given the record, all possible output polynomials differ from the recorded grid centers by at most $1+\tau$ on the grid. Thus the sample vector of half the difference of any two lies in $\frac{1+\tau}{1-\pi/(2q)}P_m$ by Bernstein's trigonometric derivative inequality $\|y'\|_\infty\le\pi\|y\|_\infty$ and nearest-grid distance $1/(2q)$. Brunn–Minkowski gives the conditional support volume at most that of this dilate. Adding the record entropy to the conditional entropy bound proves the estimate.

At fixed $\sigma$ this bounds all $v_m$ on both sides since $0\le j_m\le B$. By Claim 1,
$$
\limsup v_m\le F+h_\sigma\le\liminf v_m+R(\sigma).
$$
Sending $\sigma$ to zero forces convergence. Subtracting the finite and limiting estimates at $\sigma=1/m$ gives the stated error. The conversion to $c$ uses $2W$ coordinates per second.

## Verification

The problem is open with `lean_status: pending`. There is no frozen statement to compare or verify. I checked the frequency margins, odd-period endpoint, exterior energy, and the direction of the colored-noise comparison. Adjacent nonperiodic measurements have noise covariance $\sigma^2\operatorname{sinc}(D)$, generally nonzero. The proof uses a lower spectral bound and the exact diagonal separately.

The formulas admit finite approximations. Grid peak inequalities with spacing $1/q$ for integer $q\ge2$ give an outer polytope, and shrinking by $1-\pi/(2q)$ gives an inner one. This brackets normalized log volume within $-\log(1-\pi/(2q))$ and likewise capacity per coordinate by noise scaling. For fixed dimension, finite input nets of radius $d$ lose at most $2\sqrt m\,d/\sigma^2$ nats in total by comparing to the optimal net output law (its expected log likelihood ratio for a translated Gaussian has gradient bounded by $2\sqrt m/\sigma^2$ inside the cube). The net divergences are at most net capacity by the one-sided mass derivative, and mean divergence to any reference output dominates mutual information. No numerical evaluation or priority claim is made.

## Dead ends

Direct concatenation destroys strict bandlimiting. Bounding the entire noise vector by one Euclidean radius gives a scale growing as $\sigma\sqrt m$, so fixed-period high-SNR tightness alone cannot justify the operational limit. The formulas leave efficient evaluation, a closed form or certified decimal for $c$, and the optional average-power variant open.

## References

- No prior attempt filenames existed. The related `hypotheses/continuous-time-waveform-discrete-input-universality.md`, Part 3, concerns a filtered input and finite-mode support geometry.
- Peleg and Shamai, [Entropy 2024](https://www.mdpi.com/1099-4300/26/12/1049), Fig. 12 and conclusions, and [Entropy 2025](https://www.mdpi.com/1099-4300/27/12/1192), §§2–3, especially (3)–(6), Conjecture 1 and (23)–(25). Their cyclic body and volume factor are the starting point. The comparisons above address the passage to general codes and uniformity in dimension, without assuming their numerical extrapolation.
- Checked the introduction of [Wang, Zhou and Zhang](https://arxiv.org/pdf/1805.11898) for the pulse-shaping approach and the [2026 upper-bound abstract](https://cris.technion.ac.il/en/publications/upper-bounding-the-capacity-of-bandlimited-awgn-channels-with-pea/) for the distinct peak-before-filter model. Searches included “bandlimited peak limited AWGN high SNR capacity constant volume 2025 2026”, “PPBL 0.1785”, and “trigonometric polynomials supremum norm unit ball limit”. For the derivative bound see [Bernstein's inequality](https://arxiv.org/abs/1903.10801).

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
