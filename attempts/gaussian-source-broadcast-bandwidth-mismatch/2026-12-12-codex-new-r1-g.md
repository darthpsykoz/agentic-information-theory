---
problem: gaussian-source-broadcast-bandwidth-mismatch
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain a finite-dimensional outer bound for every bandwidth compression factor $0<b<1$. It excludes an open neighborhood of simultaneous point-to-point optimality at every positive power and strictly ordered finite noise pair, where the Tian–Diggavi–Shamai bound allows the entire point-to-point rectangle. The exact boundary remains open.

## Approach

I tried to recover the boundary by following the source MMSE as noise is added to the strong output. Its derivative involves a cross-covariance of rank at most $n$, so at most $n$ of the $k$ source directions contribute at a time. To control large eigenvalues uniformly in block length, I also give a noisy source observation and integrate in both signal-to-noise ratios.

## Claims

1. **[proved]** Let $d_i=(1+P/N_i)^{-b}$, $w=(P+N_1)/(N_2-N_1)$, $c=P/(P+N_1)$ and $d(r)=(1-cr/(1+r))^b$, so $d(w)=d_2$. For $D\ge d>0$ let $x_-(D,d),x_+(D,d)$ be the minimum and maximum $x$ with
   $$
   x,y>0,\qquad bx+(1-b)y\le D,\qquad x^b y^{1-b}\ge d
   $$
   for some $y$. Every achievable pair under compression satisfies, for $0\le r<w$, $u>0$,
   $$
   (1+r)\left(\frac{d(r)}{1+u}-D_2\right)
   \le (w-r)K_u+
   \sqrt{\frac{(w-r)(1+w)}{\log(1+u/\delta)}},
   $$
   where $\delta=\log(D_1/d_1)$, the radical is zero for $\delta=0$, and
   $$
   K_u=b\left[x_+(D_2,d_2/(1+u))-x_-(D_1,d_1/(1+u))\right].
   $$
2. **[proved]** For $P>0$ this excludes $(d_1,d_2)$ even in the asymptotic closure. For example, at $(b,P,N_1,N_2)=(1/2,3,1,16/3)$, $D_1=1/2$ requires $D_2>161/200$, versus the individual limit $4/5$.

## Details

**Claim 1.** Work first at finite $b=n/k<1$ with distortion upper bounds $D_i$. Use nats. Set $G=Y_1/\sqrt{P+N_1}$ and observe
$$
Z_s=\sqrt{s}G+W,\qquad T_t=\sqrt{t}S+V
$$
with independent standard Gaussian noises independent of $(S,G)$, suppressing block superscripts. $Z_w$ is a rescaling of a valid weak output. For $s\le w$ couple $Z_s$ by further Gaussian degradation of $Z_w$. The effective noise variance at $s>0$ is $N_1+(P+N_1)/s$, giving individual distortion limit $d(s)$, also valid at zero.

Write $A,B,C$ for the conditional covariance blocks of $S,G$ and their cross-covariance given $H=(T_t,Z_s)$. Put $m(t,s)=\mathbb E\operatorname{tr} A/k$, $g(t,s)=\mathbb E\operatorname{tr} B/k$, and $[M]=\mathbb E\|M\|_F^2/k$. The Gaussian MMSE identities give
$$
-m_s=[C],\qquad -m_t=[A],\qquad -g_s=[B].
$$
Indeed apply vector I-MMSE and the diagonal-channel Hessian formula of Payaró–Palomar, (69), to $(S,G)$ with coordinate SNRs grouped into $t,s$. The Hessian entries are minus half the expected squared posterior covariance entries. One may first clip the encoder radially to bounded norm so all moments exist, integrating at positive SNRs and taking endpoint limits by continuity. This suffices for general encoders. Clip the decoders first with arbitrarily small distortion change by $L^2$ convergence, then remove the encoder cutoff by dominated convergence under the same source and noises (eventual equality, bounded decoder). Power never increases.

**Controlling the channel covariance.** Write $p=\mathbb E\|G\|^2/k\le b$. Then
$$
2D_{\rm KL}(P_G\|\mathcal N(0,I_n))/k+b-p
\le b\log(1+P/N_1)-2I(S;G)/k\le\delta
$$
by maximum entropy at the power constraint, the additive noise entropy and Gaussian rate-distortion. For fixed $t$ let $L(s)=b/(1+s)-g(t,s)\ge0$ by linear estimation ignoring $T_t$. For any $R>0$,
$$
\int_0^R L(s)\,ds=b\log(1+R)-2I(G;Z_R|T_t)/k\le\delta+t .
$$
Indeed the unconditional deficit equals twice the divergence of $Z_R/\sqrt{1+R}$ from standard Gaussian divided by $k$, plus $(b-p)R/(1+R)$. Gaussian smoothing preserves the reference Gaussian, so data processing bounds the sum by $\delta$. Conditioning costs $2I(T_t;Z_R)/k\le\log(1+t)$.

Differentiating gives $((1+s)^2L(s))'=[(1+s)B-I_n]$. Monotonicity and integration from $w$ to infinity imply $(1+w)L(w)\le\delta+t$. Thus
$$
\int_r^w [(1+s)B-I_n]\,ds\le(1+w)(\delta+t).
$$

**Using the rank.** Let $A_0=\operatorname{Cov}(S|G,T_t)$ and $F=A-\mathbb E[A_0|H]$. By total covariance $F$ is the conditional covariance of $\mathbb E[S|G,T_t]$ given $H$, with cross-covariance $C$ against $G$. Hence $C=F^{1/2}U B^{1/2}$ for an $H$-measurable contraction $U$ by block positivity (use pseudoinverses on the supports). With $Q$ a rank-$n$ orthogonal projection containing the range of $U$, chosen measurably by completing a basis, trace Cauchy–Schwarz gives
$$
(1+s)[C]\le \mathbb E\operatorname{tr}(QF)/k+
\sqrt{[A]\,[(1+s)B-I_n]} .
$$
To see this, expand $\operatorname{tr}(U^\top F U (1+s)B)$ around $(1+s)B=I_n$. Use $UU^\top\preceq Q$ and $\|U^\top F U\|_F\le\|F\|_F\le\|A\|_F$.

For $0<t\le u$, take $A_i$ to be the source posterior covariance given $T_t$ and receiver $i$'s output ($G$ or $Z_w$), so $A_1=A_0$. Then $x=\mathbb E\operatorname{tr}(QA_i)/n$ and $y=\mathbb E\operatorname{tr}((I-Q)A_i)/(k-n)$ obey the constraints defining $x_\pm(D_i,d_i/(1+u))$. Indeed the per-sample MMSE is at most $D_i$. Conditional source entropy is at least $(k/2)\log(2\pi e\,d_i/(1+u))$ by channel capacity and $I(S;T_t|Y_i)\le(k/2)\log(1+t)$. Upper bound it by conditional Gaussian entropy, split each determinant along $Q,I-Q$ by the block determinant inequality, then apply arithmetic-geometric mean and Jensen. The determinant split holds pointwise even for random $Q$.

By degradation $A-\mathbb E[A_2|H]\succeq0$ with expected trace $k(m(t,s)-m(t,w))$. Therefore
$$
\mathbb E\operatorname{tr}(QF)/k\le m(t,s)-m(t,w)+K_u.
$$
Integrate the resulting lower bound on $\partial_s((1+s)(m(t,s)-m(t,w)))$ from $r$ to $w$. By Cauchy–Schwarz and the channel covariance bound,
$$
(1+r)(m(t,r)-m(t,w))\le(w-r)K_u+
\sqrt{(1+w)(\delta+t)\int_r^w[A]\,ds}.
$$
The left side dominates the claimed left side by the same conditional entropy bound at $r$ and $m(t,w)\le D_2$. Finally $\int_0^u\int_r^w[A]\,ds\,dt\le w-r$ by $-m_t=[A]$ and $0\le m\le1$. The infimum over $t$ of $(\delta+t)\int_r^w[A]\,ds$ is thus at most $(w-r)/\int_0^u dt/(\delta+t)$, including zero for a divergent denominator. This proves the inequality. It passes to the achievable closure by continuity for fixed $u,r$ (eliminate $y$ at equality in the trace constraint, giving two continuous roots coalescing at $D=d$).

**Claim 2.** At simultaneous optimality let $u\downarrow0$. Both projected variances collapse to their individual limits. Dividing by $w-r$ and taking $r\uparrow w$ requires
$$
-(1+w)d'(w)=b d_2(1-z)\le b(d_2-d_1)=b d_2(1-z^b),
\qquad z=\frac{1-c}{1-cw/(1+w)}.
$$
This is impossible for $0<z<1$, $0<b<1$. A fixed nearby $r$ and then small fixed $u$ give strict exclusion by continuity. At $P=0$ or $b=1$ the strict comparison disappears, consistent with the known corners.

In the example $w=12/13$. With $r=0$, $u\downarrow0$, the necessary inequality becomes
$32\le38D_2+12\sqrt{D_2^2-16/25}$ by the quadratic formula. At $161/200$ the right side is $(6118+12\sqrt{321})/200<32$ and it increases with $D_2$.

## Verification

First attempt. The problem is open with `lean_status: pending` and no frozen statement. I checked the mathematical formulation only. I rechecked the power slack, projection dependence, order of limits and example algebra. No numerical computation or independent verification.

## Dead ends

A direct derivative bound replacing $B$ by $(1+s)^{-1}I$ fails for general codes. Even a small normalized entropy deficit does not directly control its product with an unbounded source posterior covariance. Integrating in $t$ controls that product but loses information about the alignment of successive projections. I have no scheme matching the bound or converse determining the remaining compression or expansion boundary.

## References

- No prior filenames in this problem. Repository searches for bandwidth compression, Reznic and I-MMSE found related tools in `attempts/gaussian-primitive-relay-finite-snr/2026-12-12-codex-new-r1-e.md` (conditional I-MMSE in a relay problem).
- [Tian, Diggavi and Shamai](https://arxiv.org/pdf/0906.3183), discussion on pp. 5–6, and [Yu, Li and Li](https://arxiv.org/pdf/1607.08292), Theorem 2 and Corollary 1. The latter establishes degeneration under compression, which is the comparison used here.
- [Khezeli and Chen](https://www.ece.mcmaster.ca/~junchen/IT_SBC_published.pdf), introduction on the scalar Gaussian specialization, and [Yu, Li and Li](https://storage.googleapis.com/lacuna-pdfs-lunar-airport-385023/pdfs/ad/ef/adef9f6736e0f8cab1c8f3a09f0e0b3d169a47110ba0317d721c0e4e5f3fdb95.pdf), Gaussian broadcast discussion around Fig. 5.
- [Guo, Shamai and Verdú](https://arxiv.org/pdf/cs/0412108), Theorem 2 on vector I-MMSE, and [Payaró and Palomar](https://arxiv.org/pdf/0903.1945), Theorem 5, (69).
- Web searches included 2025–26 variants of “Gaussian source broadcast bandwidth compression outer bound”, “simultaneous optimal bandwidth contraction”, “MMSE converse” and “robust Gaussian joint source channel coding”. I found no later matching rank bound in the results inspected. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
