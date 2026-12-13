---
problem: binary-input-isi-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt audits the two earlier attempts and then proves a sharp low-SNR law for first-order Markov inputs on the dicode channel. Audit: Claim 1 of [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md), the "exactly computable" enclosure behind its `full-solution-claim` label, is correct but classical (Gallager 1968, §4.6). It does not resolve the problem as the catalog intends. Its Claims 2–3 check out independently. New results:

- The best first-order Markov rate is $C_1=2s^2-4s^3+O(s^{13/4})$, with an explicit closed-form upper bound $C_1\le 2s^2-4s^3+28s^4$ for $s\le1/6$.
- Combined with r1-c's $C=2s^2-4\sqrt{2/3}\,s^3+O(s^{7/2})$, this gives $(C-C_1)/s^3\to 4-4\sqrt{2/3}\approx0.734$.
- For every Markov order $r=o(1/s)$ there is a gap of at least $0.2499\,s^3(1-o(1))$.

## Approach

1. Check the earlier proofs line by line, and check the literature for what was already known: the first-order term is known from Soriaga–Pfister–Siegel 2003, and the block sandwich is Gallager's.
2. The converse for first-order chains uses the Gaussian maximum-entropy bound in spectral form. For a two-state chain the Szegő integral $\frac12\int\log(1+s^2S_D)$ has a closed form, which gives an elementary inequality.
3. Achievability for the *actual* stationary Markov input, as opposed to independent blocks, uses three pieces. First, a block chain rule. Second, r1-c's $\chi^2$ estimate for $I(A;sA+G)$. Third, the strong data-processing (Dobrushin) inequality, which controls the information that past outputs carry about the next block.
4. For general order $r$, the alternating-string recursion from r1-c's Claim 3 gives geometric decay of the run probability $q_k$. That lower-bounds the correlations entering r1-c's converse inequality (1).

## Claims

Normalization as in r1-c: $s=1/\sigma$, nats, and $U_t=(-1)^tX_t$, so that $D_t=X_t-X_{t-1}=(-1)^t(U_t+U_{t-1})$ and the output is $sD_t+Z_t$ with $Z_t\sim N(0,1)$. $C_r(s)$ is the supremum of information rates of homogeneous binary Markov inputs of order $\le r$, with arbitrary initialization (the same convention as both earlier attempts). $C(s)=C_{\rm dicode}(1/s^2)$.

1. **[proved] (Audit: r1-c Claim 1 is classical.)** The sandwich $B_n/(n+1)\le C\le B_n/n$ is the finite-state-channel bound of Gallager (1968, Thm. 4.6.1 and §4.6), where the state count is 2 and $\log 2/n$ is the boundary term. Soriaga–Pfister–Siegel (2003) already use it for continuous-output binary ISI channels. Computability then follows by routine quantization. The r1-c proof is correct, but it does not resolve the problem in the intended sense: with this reading the problem has been settled since 1968. r1-c's `type` should be `partial-result`; its new content is Claims 2–3. *(Recommendation only; I did not edit that file.)*
2. **[proved] (Audit: r1-c Claims 2–3 re-derived.)** I independently re-derived the following:
   - the converse inequality (1) of r1-c, including the factor $2(1-k/m)$, the cubic remainder $\tfrac83 ms^2$, and $b_k\ge1-2kp$;
   - the loss functional $2a+4/(3a)$ with minimizer $a_*=\sqrt{2/3}$;
   - the achievability identity $I=s^2\operatorname{tr}K/2-D(f\phi\Vert\phi)$ with the Jensen floor $f\ge e^{-2ms^2}$;
   - $\operatorname{tr}K^2/m\simeq 16\cdot2\ell/3$;
   - the alternating-string identity $q_{k+2}=q_k t_+t_-$ for $k+1\ge r$.

   I found no error. A literature check found that the first-order term $2s^2$ (low-rate Shannon limit with $G_{\rm opt}=4$) is Soriaga–Pfister–Siegel 2003. I found no prior source for the $s^3$ term.
3. **[proved] (Converse for order one, explicit.)** For $0<s\le 1/6$,
   $$C_1(s)\ \le\ \max_{\lambda\in(-1,1)}G(\lambda,s)\ \le\ 2s^2-4s^3+28s^4,$$
   $$G(\lambda,s)=\tfrac12\log\frac{a+\sqrt{a^2-b^2}}{2},\quad a=1+\lambda^2+2s^2(1-\lambda^2),\quad b=2\lambda+2s^2(1-\lambda^2).$$
4. **[proved] (Achievability for order one.)** The stationary symmetric chain with $P(X_t=X_{t-1})=s$ achieves
   $$J\ \ge\ 2s^2-4s^3-2s^3(e^{6ms^2}-1)-4s^4e^{6ms^2}-\frac{(2s+s^2)^{3/2}}{m}$$
   for every integer $m\ge1$. With $m=\lceil s^{-7/4}\rceil$ this is $2s^2-4s^3-O(s^{13/4})$. Hence
   $$C_1(s)=2s^2-4s^3+O(s^{13/4}),\qquad \lim_{s\downarrow0}\frac{C(s)-C_1(s)}{s^3}=4-4\sqrt{2/3}\approx0.73401 .$$
   The second statement uses r1-c Claim 2, which I checked in Claim 2. Thus at low SNR, optimized first-order Markov inputs lose a factor $\sqrt{3/2}$ in the second-order (cubic) coefficient. This turns the qualitative $C_1<C$ of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) Claim 1 into a quantitative statement as $s\downarrow0$, with the exact constant.
5. **[proved] (All slowly growing orders.)** For any orders $r=r(s)\ge1$ with $s\,r(s)\to0$,
   $$\limsup_{s\downarrow0}\frac{C_{r(s)}(s)-2s^2}{s^3}\ \le\ -8\sqrt{\ln2-\tfrac12}\approx-3.51588,$$
   so $\liminf_{s\downarrow0}(C-C_{r(s)})/s^3\ge 8\sqrt{\ln 2-1/2}-4\sqrt{2/3}\approx0.24989>0$. This sharpens r1-c Claim 3, which says only that the order must grow, to an explicit gap for all orders $o(1/s)$.
6. **[conjectural] (Fixed order is no better than order one at low SNR.)** For every fixed $r\ge1$, $C_r(s)=2s^2-4s^3+o(s^3)$. The heuristic argument is in Details §6.
7. **[sketch] (Two-tap channels.)** For $Y_t=X_t+\alpha X_{t-1}+Z_t/s$ with $\alpha\ne0$ fixed, the same arguments give
   $$C_\alpha=(1+|\alpha|)^2\bigl[\tfrac{s^2}{2}-\sqrt{2|\alpha|/3}\,s^3\bigr]+O(s^{7/2}),\qquad C_{1,\alpha}=(1+|\alpha|)^2\bigl[\tfrac{s^2}{2}-\sqrt{|\alpha|}\,s^3\bigr]+o(s^3).$$
   The ratio of the cubic coefficients is again $\sqrt{3/2}$.

## Details

### 1. Gallager's sandwich

Gallager's Theorem 4.6.1 (for $A$ states) gives sandwich bounds of the form $\underline C_N-\log A/N\le \underline C\le\overline C\le\overline C_N(+\log A/N)$. I am quoting the form from memory: I did not reread the book here, and the exact constants are not rechecked. In the free-start formulation the per-block quantities are exactly r1-c's $B_n$. For the dicode channel $A=2$, and the channel is indecomposable. Gallager's proofs are for finite alphabets. Soriaga–Pfister–Siegel (2003, Thm. 1 proof and footnote 2) apply the same theory to the Gaussian-output binary ISI channel. The quantization and grid-search argument in r1-c is a correct, routine way to make the sandwich effective, and I checked its error terms. The binary-input analogue of Chen–Siegel (2008, Markov inputs approach capacity) gives a second classical convergent scheme. Consequently, the problem file's phrase "or by an exactly computable characterization" is satisfied in a weak sense by 1968-era results. The problem text should say what is wanted beyond that: a closed form or a finite-dimensional/single-letter characterization.

### 3. Converse for first-order chains

*Reduction to invariant laws.* Fix $m$ and split $Y^n$ into blocks $Y_{B_j}$ of $m$ outputs. Outputs are conditionally independent given inputs, so
$$I(X^n;Y^n)\le\sum_j I(X^+_{B_j};Y_{B_j}),$$
where $X^+_{B_j}$ denotes the $m+1$ inputs feeding block $j$. The Gaussian maximum-entropy bound gives $I(X^+_{B_j};Y_{B_j})\le\frac12\log\det(I+s^2K_j)$, where $K_j$ is the raw second-moment matrix of $D$ on block $j$. By concavity of $\log\det$, the Cesàro average over $j$ is at most $\frac12\log\det(I+s^2\bar K_N)$. For a finite Markov chain, Cesàro averages of window laws converge to an invariant window law with the same kernel. Hence
$$\limsup_n\tfrac1n I\le \tfrac1{2m}\log\det(I+s^2K_m^{\rm inv})$$
for every $m$. Letting $m\to\infty$, Szegő's theorem, which applies because the symbol $1+s^2S_D\ge1$ is continuous, gives
$$\text{rate}\le \tfrac12\int_{-\pi}^{\pi}\log(1+s^2S_D(\omega))\tfrac{d\omega}{2\pi}.$$
This argument avoids any stationarity assumption on the actual input.

*Spectrum.* Consider a two-state chain with flip probabilities $f_\pm$ that is irreducible and aperiodic. Put $\lambda=1-f_+-f_-\in(-1,1)$ and $\nu=1-\mu^2\in(0,1]$, where $\mu$ is the stationary mean. Then
$$E[X_0X_k]=\mu^2+\nu\lambda^{|k|}.$$
The mean cancels in $D$, so
$$S_D(\omega)=\nu\,\frac{2(1-\cos\omega)(1-\lambda^2)}{1+\lambda^2-2\lambda\cos\omega}.$$
The remaining cases need no computation:
- a reducible chain has invariant laws that are constant sequences, so $D\equiv0$;
- the periodic chain has a line spectrum, and $\frac1{2m}\log(1+4ms^2)\to0$.

In both cases the bound is $0$. $S_D$ is linear in $\nu$, so take $\nu=1$. Write $1+s^2S_D=(\alpha_1-\beta_1\cos\omega)/(\alpha_0-\beta_0\cos\omega)$ and use $\int\log(\alpha-\beta\cos\omega)\frac{d\omega}{2\pi}=\log\frac{\alpha+\sqrt{\alpha^2-\beta^2}}2$. The denominator integrates to $\log 1=0$, and the numerator gives $G(\lambda,s)$. Code Part 1 checks the closed form against quadrature to 12 digits.

*Elementary inequality.* Put $\varepsilon=1+\lambda\in(0,2)$, $c=s^2(2-\varepsilon)$, $T=\sqrt{\varepsilon^2+4c\varepsilon}$ and $w=(a+\sqrt{a^2-b^2})/2$. Then $a^2-b^2=(2-\varepsilon)^2T^2$, and direct expansion gives
$$w-1=\tfrac{2-\varepsilon}{2}\big[(T-\varepsilon)+2s^2\varepsilon\big].$$
From $T\le\varepsilon+2c$ we get $T-\varepsilon=4c\varepsilon/(T+\varepsilon)\ge 2c\varepsilon/(\varepsilon+c)$, so $T+\varepsilon\ge 2\varepsilon(\varepsilon+2c)/(\varepsilon+c)$. Then
$$T-\varepsilon=\frac{4c\varepsilon}{T+\varepsilon}\le\frac{2c(\varepsilon+c)}{\varepsilon+2c}=2c-\frac{2c^2}{\varepsilon+2c},$$
and therefore
$$w-1\le 4s^2-2s^2\varepsilon-\frac{s^4(2-\varepsilon)^3}{\varepsilon+2s^2(2-\varepsilon)}.$$
Use $\log w\le w-1$ and split into two cases.
- If $\varepsilon\ge4s$, then $G\le 2s^2-s^2\varepsilon\le 2s^2-4s^3$.
- If $\varepsilon<4s$, use $(2-\varepsilon)^3\ge 8(1-2s)^3\ge8(1-6s)$ and $\varepsilon+2s^2(2-\varepsilon)\le z:=\varepsilon+4s^2$. Then
$$G\le 2s^2-\Big[s^2z+\frac{4s^4(1-6s)}{z}\Big]+4s^4\le 2s^2-4s^3\sqrt{1-6s}+4s^4\le 2s^2-4s^3+28s^4,$$
by AM–GM and $\sqrt{1-6s}\ge1-6s$.

At the optimum $\varepsilon^*\approx 2s$, so the U-frame change probability is $p=\varepsilon/2\approx s$. The expansion is $G(\lambda,s)=2s^2-(2a+2/a)s^3+O(s^4)$ with $\varepsilon=2as$. The numerics (Part 1) give $(2s^2-\max G)/s^3=3.9940$ at $s=10^{-3}$ and $\varepsilon^*/(2s)\to1$. They also show the slack in the bound is $\approx 22s^4$, so the constant 28 is not tight.

### 4. Achievability for the symmetric first-order chain

The chain has U-change probability $p$, so U is a homogeneous symmetric chain and $EA=0$, where $A_t=U_t+U_{t-1}$. Fix the block length $m$.

*Chain rule.* $I(X^n;Y^n)=\sum_jI(X^n;Y_{B_j}\mid Y_{<B_j})$, and
$$I(X^n;Y_{B_j}\mid Y_{<B_j})\ \ge\ I(X^+_{B_j};Y_{B_j}\mid Y_{<B_j})\ \ge\ I(X^+_{B_j};Y_{B_j})-I(Y_{<B_j};Y_{B_j}).$$
The last step uses $I(X^+,Y_<;Y_B)\ge I(X^+;Y_B)$. There is no guard symbol, so no rate is lost.

*Block term.* This is r1-c's argument with $f\ge e^{-2ms^2}$ (Jensen, $EA=0$), $g(x)=x\ln x-x+1\le (x-1)^2/(2\min(1,x))$, and $E[e^X-1]\le e^{4ms^2}EX^2/2$ for $X=s^2A^\top A'$. Together these give
$$I(A;sA+G)\ \ge\ \frac{s^2\operatorname{tr}K}{2}-\frac{e^{6ms^2}s^4\operatorname{tr}K^2}{4}.$$
For this chain $E[A_iA_{i+k}]=\rho^{k-1}(1+\rho)^2$ for $k\ge1$, where $\rho=1-2p$, and $EA^2=4(1-p)$. Therefore
$$\operatorname{tr}K^2\le16m[(1-p)^2+(1-p)^3/(2p)].$$
With $p=s$:
$$\frac{I(A;sA+G)}m\ \ge\ 2s^2-2s^3-e^{6ms^2}(2s^3+4s^4).$$

*Past–block coupling term.* Given $U_{t_0}$, where $t_0$ is the first input feeding the block, the past outputs and the block outputs are independent (first-order Markov property). The strong data-processing inequality with Dobrushin's coefficient gives
$$I(Y_<;Y_B)\le\eta_{\rm TV}(U_{t_0}\to Y_<)\,I(U_{t_0};Y_B).$$
For binary input, $\eta_{\rm TV}$ is the total variation between the two conditional laws.

To bound it, couple the chains started from $\pm$ maximally. They stay opposite until a $\mathrm{Geom}(2p)$ coalescence time $\tau$, so $E\|\Delta A\|^2\le16E\tau+4=8/p+4$. Joint convexity of KL then gives $D(P_{\cdot|+}\Vert P_{\cdot|-})\le s^2(8/p+4)/2=4s+2s^2$ at $p=s$, in both time directions by reversibility. Therefore:
- $\mathrm{TV}\le\sqrt{D/2}=\sqrt{2s+s^2}$ (Pinsker);
- $I(U_{t_0};Y_B)\le\frac12D=2s+s^2$, by convexity for uniform binary input.

So $I(Y_<;Y_B)\le(2s+s^2)^{3/2}$. Dividing by $m$ and summing the bounds gives Claim 4.

The fixed initial sign $X_0=+1$ changes the information by at most $2\ln 2$ in total. Combined with Claim 3, this gives the expansion. r1-c Claim 2 supplies $C\ge2s^2-4\sqrt{2/3}s^3-O(s^{7/2})$, which gives the limit of $(C-C_1)/s^3$.

### 5. Orders $r=o(1/s)$

Apply the invariant-law reduction (§3) and r1-c's inequality (1) with $m=\lceil s^{-3/2}\rceil$. Write $p=as$ and $q_k=P(U_0=\dots=U_k)$ under the invariant law. Then:
- $R_j=1-2P(U_0\ne U_j)\ge 2q_j-1$, so $b_k=(2R_k+R_{k-1}+R_{k+1})/4\ge(2q_{k+1}-1)_+$, using that $q$ is decreasing;
- the union bound gives $q_r\ge1-rp$;
- r1-c's identity gives $q_{k+2}=q_kt_+t_-$ for $k\ge r-1$. Here constant U-strings are alternating X-strings, and extending one by two symbols costs the product of the two alternating-transition probabilities;
- $q_r-q_{r+2}\le2p$, so $\tau:=t_+t_-\ge1-2p'$ with $p'=p/(1-rp)$.

Hence, using $r\ge1$,
$$q_k\ge(1-rp)(1-2p')^{k/2}\quad\text{for all }k\ge0.$$
For $a$ in a compact subset of $(0,\infty)$ and $rs\to0$, the Riemann sum $8s\sum_k(1-k/m)(2q_{k+1}-1)_+^2$ is at least
$$8\int_0^\infty(2e^{-ax}-1)_+^2\,dx-o(1)=\frac{8(\ln2-\tfrac12)}a-o(1).$$
The lower bound on $q$ is monotone in $a$, and the support $k\lesssim \ln 2/(as)\ll m$. So the loss is at least
$$2a+\frac{8(\ln 2-1/2)}a-o(1)\ \ge\ 8\sqrt{\ln2-1/2}-o(1).$$
The excluded ranges of $a$ are harmless:
- for $a\ge2$ the term $2a\ge4$ already exceeds the bound;
- for $a\le a_0=0.38$, monotonicity gives loss $\ge 8(\ln2-1/2)/a_0-o(1)>4$.

The constant $\ln 2-\tfrac12$ comes from the crude parity bound $R\ge 2q-1$. The exponential profile $e^{-2ax}$ would give $1/(4a)$ instead of $0.193/a$, and then the loss would be $4$.

### 6. Heuristic for Claim 6 (fixed $r$)

Let $V_t$ be the U-sign of the most recent alternating X-context of length $r$, which is a "long run". Then:
- $P(U_t\ne V_t)\le rp$, so $|R_k-E V_0V_k|=O(rp)$;
- from an alternating context the future is a fresh copy of the chain, so V-changes form a semi-Markov alternation;
- its holding times are geometric (geometrically many attempts, each with a geometric wait) plus excursion times whose expected total per holding period is $O(r)$;
- each V-change consumes at least one U-change, so the V-change rate is $\le p$.

On the scale $1/s$ this forces $E V_0V_k\ge e^{-2pk}(1-o(1))$, hence $\sum b_k^2\ge(1-o(1))/(4p)$ and loss $\ge 2a+2/a\ge4$. I have not written the excursion-length control rigorously, and the two-step periodicity of the U-frame kernel adds bookkeeping. Hence the label.

### 7. Two-tap channel (sketch)

For $\alpha<0$, $E(X_t+\alpha X_{t-1})^2=(1+|\alpha|)^2-4|\alpha|p$, and the lag-$k$ moments are $\ge(1+|\alpha|)^2(1-2kp)$, with the same structure as for $\alpha>0$ without the modulation. So the loss functional becomes:
- $2|\alpha|a+(1+|\alpha|)^4/(12a)$ for capacity (triangular profile);
- $2|\alpha|a+(1+|\alpha|)^4/(8a)$ for order one (exponential profile).

Minimizing gives the stated coefficients, which reduce to $4\sqrt{2/3}$ and $4$ at $|\alpha|=1$. I have not rechecked the error terms uniformly in $\alpha$. The expansion is not uniform as $\alpha\to0$, where $a^*\to\infty$.

## Verification

- `code/first_order_low_snr.py` (run from the repo root: `python3 attempts/binary-input-isi-capacity/code/first_order_low_snr.py`, about 20 s, seeds 1–3) does the following:
  1. It checks the closed form $G$ against `scipy.integrate.quad` of $\frac12\int\log(1+s^2S_D)$ at 15 parameter pairs, with agreement to about $10^{-12}$.
  2. It maximizes $G$ over $\lambda$ for $s\in\{1/6,\dots,10^{-3}\}$ and reports $(2s^2-\max G)/s^3$ = 3.18, 3.47, 3.72, 3.88, 3.94, 3.97, 3.988, 3.994 for $s=1/6,0.1,0.05,0.02,0.01,0.005,0.002,0.001$. It also confirms $2s^2-4s^3+28s^4-\max G>0$ at each listed $s$.
  3. It runs a Monte Carlo forward-recursion estimate of the true rate of the symmetric chain with $p=s$, with 3 seeds × 4000 chains × 5500 counted steps:

| $s$ | MC rate | $G(\lambda,s)$ | $\max G$ | $2s^2-4s^3$ | i.u.d. Gaussian bound |
|---|---|---|---|---|---|
| 0.25 | 0.077179 ± 0.000083 | 0.077626 | 0.080043 | 0.062500 | 0.057341 |
| 0.15 | 0.033503 ± 0.000069 | 0.033747 | 0.034030 | 0.031500 | 0.021776 |
| 0.10 | 0.016260 ± 0.000074 | 0.016482 | 0.016529 | 0.016000 | 0.009853 |

  The MC rates lie between the achievability expansion and the Gaussian bound, as Claims 3–4 require. These are sanity checks only. They do not establish the asymptotics. In particular, the higher-order corrections are visible at $s\ge0.1$.
- Lean: `lean_status: pending`, and no frozen statement exists. The results are asymptotic analysis, so no Lean module was written. The natural formal target is the elementary inequality of §3: with $T^2=\varepsilon^2+4s^2\varepsilon(2-\varepsilon)$, $T\ge0$, $0<\varepsilon<2$, $0<s\le1/6$, prove $\frac{2-\varepsilon}{4}(T-\varepsilon+2s^2\varepsilon)\le2s^2-4s^3+28s^4$. This is a good candidate for a later `PaperProofs` lemma.
- I did not audit the high-SNR proofs of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md). Its Claim 1 ($C_1<C$ for all $s$) is consistent with Claim 4 here, which gives the exact low-SNR gap $0.734s^3$.

## Dead ends

- **Achievability via conditioning on block-boundary symbols.** Using $I(X;Y)\ge I(X;Y\mid S)$ with $S$ the boundary inputs, as in the standard Markov-rate lower bound, removes variance in a boundary layer of length $\sim1/p\sim1/s$. That costs $\Theta(s^2/p)/m=\Theta(s/m)$ per symbol. This is $o(s^3)$ only if $m\gg s^{-2}$, where the Jensen factor $e^{2ms^2}$ in the $\chi^2$ step blows up. The chain-rule-plus-SDPI route (§4) avoids the boundary loss because noisy past outputs reveal $U_{t_0}$ only with SNR $O(s)$.
- **Bounding $D$ by $\log(1+\chi^2)$ over the whole sequence**, which would make the rate computable as a Perron eigenvalue of a tilted product chain, loses exactly a factor 2 in the cubic term. The reason is that $D\approx\chi^2/2$ only when $\chi^2$ is small, and over long sequences it is not.
- **Bounding $I(Y_<;Y_B)$ by $I(U_{t_0};Y_B)$ alone** gives $\Theta(s)$ per block, which is too large. The extra contraction factor $\eta_{\rm TV}=O(\sqrt s)$ is essential.
- **Fixed-order converse via $R\ge2q-1$ only** gives the constant $8\sqrt{\ln2-1/2}=3.516$, not 4. Closing this gap needs parity information about multiple changes (§6).

## References

- Prior attempts: [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md) (audited; inequality (1), Claim 2 achievability and the $q_k$ identity reused), [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) (conventions; Claim 1 consistent).
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §4.6 (Thm. 4.6.1) and p. 178. These are cited from Soriaga–Pfister–Siegel, whose text I read. I did not reread Gallager's book here.
- J. B. Soriaga, H. D. Pfister, P. H. Siegel, "On the low-rate Shannon limit for binary intersymbol interference channels," *IEEE Trans. Commun.* 51(12):1962–1964, Dec. 2003 (published version read, [author copy](https://cmrr-star.ucsd.edu/static/pubs/low_rate_shannon_limit_isi.pdf)). It establishes the first-order term, $E_b/N_0\to\ln2/G_{\rm opt}$ with $G_{\rm opt}$ the maximum simple-cycle power, equal to $4$ here in unnormalized taps. It says nothing about second-order terms or Markov orders.
- J. Chen, P. H. Siegel, "Markov processes asymptotically achieve the capacity of finite-state intersymbol interference channels," *IEEE Trans. Inf. Theory* 54(3), 2008 (abstract only).
- R. L. Dobrushin's contraction coefficient and the SDPI $\eta_{\rm KL}\le\eta_{\rm TV}$: standard (e.g., Polyanskiy–Wu, *Information Theory: From Coding to Learning*, Ch. 33). Szegő's limit theorem for Toeplitz determinants: standard.
- Novelty check: I ran web searches for "binary input intersymbol interference channel low SNR capacity expansion dicode Markov input second-order term" and "dicode channel capacity low SNR asymptotic binary inputs ... first-order Markov optimal". The only low-SNR result found is Soriaga–Pfister–Siegel's first-order limit, together with the general zero-SNR expansion literature for memoryless channels. I found no $s^3$ coefficient for $C$ or $C_r$ and no Markov-order gap at low SNR. This is a limited search, not a priority claim.
