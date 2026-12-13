---
problem: diamond-relay-network-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The catalog's example point, $C_1=C_2=0.5$ bit and $P=1$, was already settled in 2016 by Saeedi Bidokhti and Kramer (SBK). The open set for the symmetric problem is exactly $c\in(c_{\rm th}(P),B(P))$. I did not resolve it. Instead I prove three new results, all elementary:

- At the left end of the open interval, capacity is differentiable, touches the cut-set bound and has slope exactly $1-r_{\rm th}(P)$. With the right-endpoint result of `2026-12-12-codex-new-r1-g.md`, capacity is therefore known to first order at both ends.
- The cut-set slack bounds the destination's equivocation about each relay message.
- The cut-set bound is tight at an interior point if and only if a Gaussian MAC can carry, nearly losslessly, a correlated pair $(W_1,W_2)$ that the designer chooses, with entropy profile $(nc,nc,nR_{\rm CS})$. This is a correlated-sources-over-MAC question.

Numerics support the conjecture that the cut-set bound is loose in the interior. In the wideband limit, the best single-letter non-Gaussian Marton schemes close only 9–13% of the gap between the conditionally Gaussian frontier and the cut-set bound.

## Approach

All rates are in nats; $c=C\ln 2$, $A=1+4P$, $B=\tfrac12\ln A$, $f(r)=\tfrac12\ln(1+2P(1+r))$, $g(r)=\tfrac12\ln(1+P(1-r^2))$, $h(r)=-\tfrac12\ln\frac1{1-r^2}$, $r_{\rm th}(P)=\frac{\sqrt{1+4P^2}-1}{2P}$ (root of $P(1-r^2)=r$), $c_{\rm th}=\tfrac12\ln\frac1{1-r_{\rm th}}$. The correlated cut-set bound is $R_{\rm CS}(c)=\max_{r}\min\{f(r),c+g(r),2c\}$. $K(c)$ is capacity.

1. **Literature and audit.** I read SBK arXiv v1 (1510.00994) in full text for Theorems 1–5 and Section V. I checked both prior attempts against it, and ran gemini's embedded script.
2. **Endpoints.** The direct attack on the interior stalled; the converse obstruction is described under Dead ends. I therefore looked for exact local information. At $c_{\rm th}$ the three Gaussian-Marton constraints are simultaneously tight, and an exact rational identity among their $r$-derivatives gives the slope.
3. **Necessary structure near the cut-set bound.** SBK's multi-letter characterization (their (8)–(11), attributed to Traskov–Kramer) combined with Shannon's identity
   $$I(X_1^n;X_2^n)=I(X_1^nX_2^n;Y^n)-I(X_1^n;Y^n|X_2^n)-I(X_2^n;Y^n|X_1^n)+I(X_1^n;X_2^n|Y^n)$$
   shows that the cut-set bound is exactly the multi-letter characterization with $D_n:=I(X_1^n;X_2^n|Y^n)$ dropped. The equivocation lemma then shows that $D_n$ is controlled by the cut-set slack, which gives the reduction.

## Claims

1. **[proved]** *(Catalog point settled; exact open set.)* SBK Theorem 5 (arXiv v1) gives $K(c)$ exactly for $c\le c_{\rm th}(P)$ and for $c\ge B(P)$. Their (68) equals $c_{\rm th}(P)$, i.e. $\tfrac14\ln\frac{1+2P(1+\rho)}{1-\rho^2}=\tfrac12\ln\frac1{1-\rho}$ at $\rho=r_{\rm th}$. At $P=1$ this is $0.69424$ bit, and $C(\tfrac12,\tfrac12,1,1)=\tfrac12\log_2\frac{5+\sqrt5}2=0.92760$ bit. This independently confirms Claim 1 of `2026-12-12-codex-new-r1-g.md`. The example in the problem file is therefore **not open** (a catalog error); an open example is $C_1=C_2=1$ bit, $P=1$. No paired Lean statement exists yet (`lean_status: pending`).
2. **[proved]** *(Exact first-order behaviour at the left end.)* $K(c_{\rm th})=R_{\rm CS}(c_{\rm th})$, and $K$ is differentiable at $c_{\rm th}$ with
   $$K'(c_{\rm th})=R_{\rm CS}'(c_{\rm th}^+)=1-r_{\rm th}(P)=1-\frac{\sqrt{1+4P^2}-1}{2P}.$$
   Hence on the open interval, $R_{\rm CS}(c)-K(c)=o(c-c_{\rm th})$ as $c\downarrow c_{\rm th}$. The same order of tightness holds at the right end, $R_{\rm CS}(c)-K(c)=o(B-c)$ as $c\uparrow B$, by Claim 2 of `2026-12-12-codex-new-r1-g.md` (sharpened in Claim 4 of `2026-12-12-gemini.md`). So both one-sided derivatives at the ends of the open interval are those of the cut-set bound.
3. **[heuristic]** *(Second order, numerical.)* At $P=1$ the best Gaussian scheme found falls short of the cut-set bound by $\approx0.47\,(c-c_{\rm th})^2$; the ratio is 0.417, 0.446, 0.461, 0.469, 0.473 for $\varepsilon=0.04\ldots0.0025$. This applies both with and without a Gaussian superposition $U$ (a grid search). So the true second-order coefficient of $R_{\rm CS}-K$ lies in $[0,\approx0.48]$, and is open.
4. **[proved]** *(Equivocation lemma.)* For every code, with Fano slack $n\epsilon_n$:
   $$H(W_2|Y^n)\le nc+I(X_1^n;Y^n|X_2^n)-nR+n\epsilon_n,$$
   and symmetrically for $W_1$. Hence $D_n=I(X_1^n;X_2^n|Y^n)\le H(W_1W_2|Y^n)$ is at most the sum of the two single-relay cut-set slacks plus $2n\epsilon_n$.
5. **[proved]** *(Reduction to a correlated-sources-over-MAC problem.)* Fix $P>0$ and $c\in(c_{\rm th},B)$.
   (a) For every $\eta>0$ there is $\varepsilon>0$ such that any code of rate $R\ge R_{\rm CS}(c)-\varepsilon$ and Fano slack $\epsilon_n\le\varepsilon$ satisfies three things. First, $H(W_1W_2|Y^n)\le n\eta$, so both relay messages are almost decodable at the destination. Second, $\frac1nD\bigl(P_{Y^n}\,\|\,\mathcal N(0,\bar s I_n)\bigr)\le\eta$, where $\bar s$ is the empirical output second moment. Third, the normalized empirical correlation is within $\eta$ of $r_{\rm cut}(c)$ and both average powers are within $\eta$ of $P$.
   (b) $K(c)=R_{\rm CS}(c)$ if and only if for every $\varepsilon>0$ there exist $n$, a pair $(W_1,W_2)$ and maps $f_k$ with $\frac1n\sum_i\mathbb E X_{k,i}^2\le P$ such that $H(W_k)\le nc$, $H(W_1W_2)\ge n(R_{\rm CS}(c)-\varepsilon)$ and $H(W_1W_2|Y^n)\le n\varepsilon$. Here $Y^n=f_1(W_1)+f_2(W_2)+Z^n$.
   So the interior problem is a near-lossless correlated-sources-over-MAC question (Cover–El Gamal–Salehi type) with a designable source. Any converse that improves on the cut-set bound must lower-bound $I(X_1^n;X_2^n|Y^n)$.
6. **[heuristic]** *(SBK Theorem 3 coincides with the cut-set bound inside the interval, numerically.)* At $P=1$, $C\in\{0.75,0.85,0.95,1.05\}$ bit, the Gaussian-input evaluation of SBK Theorem 3 (their (60)–(63), (66)) equals $R_{\rm CS}$ to within $10^{-6}$ (grid resolution). This is consistent with Claim 1 of `2026-12-12-gemini.md`.
7. **[heuristic]** *(Wideband: single-letter non-Gaussian Marton closes only about 10% of the gap.)* In the wideband limit, the rare-flag reduction (Claim 2(c) and Claim 3 of `2026-12-12-gemini.md`) maps each symmetric law $\mu$ to the point $(\alpha,\kappa)=(1+r-J/(2e),\,1+r)$, with $J=I_Y-I_X$. A search over discrete symmetric $\mu$ with alphabet $\le5$ maximizes the Lagrangian $(1-w)(1+r)+wJ/(2e)$. It returns a centered binary law every time. At $w=0.6/0.7/0.8$ its value is 0.806976 / 0.678721 / 0.604196, against the conditionally Gaussian frontier at 0.803582 / 0.675245 / 0.601002 and the cut-set bound at 0.833333 / 0.714286 / 0.625. The search therefore closes only 11.4% / 8.9% / 13.3% of the Gaussian-to-cut-set gap.
8. **[conjectural]** $K(c)<R_{\rm CS}(c)$ for every $c\in(c_{\rm th}(P),B(P))$ and every $P>0$. Likewise, the wideband capacity per unit power satisfies $\kappa(\alpha)<\sqrt{2\alpha}$ on $(\tfrac12,2)$.

## Details

**Claim 1.** SBK Section V states tightness for $C\le0.6942$ and $C\ge1.1610$ at $P=1$; my Part A reproduces 0.694242 and 1.160964 bits. The identity in Claim 1 uses $P=r/(1-r^2)$. Then $1+2P(1+r)=\frac{1+r}{1-r}$, so $\frac{1+2P(1+r)}{1-r^2}=\frac1{(1-r)^2}$. For the value at $c=\tfrac12$ bit, the covering bound $2c-\tfrac12\log\frac1{1-r^2}$ and the sum bound meet where $3+2r=4(1-r^2)$; the individual bounds are slack (Part A).

**Claim 2.** $K$ is concave in $c$ (time-sharing), so one-sided derivatives exist. Let $G(c)$ be the Gaussian-Marton rate (SBK (32)–(35)), $\max_r\min\{f,\,c+g,\,2c+h\}$, which is achievable. At $r=r_{\rm th}$, $c=c_{\rm th}$ all three terms equal $\tfrac12\ln\frac{1+r}{1-r}$. Since $f$ increases and $c+g$ decreases in $r\in[0,1]$, this common value is also $R_{\rm CS}(c_{\rm th})$; the constraint $2c$ is slack because $\frac1{1-r}\ge1+r$. So $G(c_{\rm th})=K(c_{\rm th})=R_{\rm CS}(c_{\rm th})$.

With $P=r/(1-r^2)$ the derivatives are
$$f'=\frac{r}{(1+r)^2},\qquad g'=-\frac{r^2}{(1-r^2)(1+r)},\qquad h'=-\frac{r}{1-r^2}.$$
This gives the exact identity $f'-2g'+h'=0$; Part C also checks it in rational arithmetic. It follows that
$$\frac{f'}{f'-g'}=\frac{2f'}{f'-h'}=1-r.$$

*Right side.* Take $r(c)=r_{\rm th}+\frac{c-c_{\rm th}}{f'-g'}$. Each of the three terms increases by $(1-r_{\rm th})(c-c_{\rm th})+O((c-c_{\rm th})^2)$; for the covering term this uses the identity. Hence $G(c)\ge G(c_{\rm th})+(1-r_{\rm th})(c-c_{\rm th})-O((c-c_{\rm th})^2)$. Conversely, $R_{\rm CS}(c)=f(r^*(c))$ with $f(r^*)=c+g(r^*)$, so the implicit function theorem gives $R_{\rm CS}'(c_{\rm th}^+)=f'/(f'-g')=1-r_{\rm th}$. The sandwich $G\le K\le R_{\rm CS}$ then fixes $K'(c_{\rm th}^+)$.

*Left side.* SBK Theorem 5 gives $K=G$ there, with active constraints $f$ and $2c+h$. The slope is $2f'/(f'-h')=1-r_{\rm th}$, so $K$ is differentiable at $c_{\rm th}$.

Part C confirms the slopes numerically at $P=0.3,1,5$.

**Claim 4.** Since $M\mapsto(W_1,W_2)$ and Fano holds, $nR\le I(W_1W_2;Y^n)+n\epsilon_n=I(W_2;Y^n)+I(W_1;Y^n|W_2)+n\epsilon_n$. Next, $I(W_1;Y^n|W_2)=h(Y^n|W_2)-h(Z^n)\le h(Y^n|X_2^n)-h(Z^n)=I(X_1^n;Y^n|X_2^n)$, because $X_2^n$ is a function of $W_2$. Finally $I(W_2;Y^n)=H(W_2)-H(W_2|Y^n)\le nc-H(W_2|Y^n)$. Rearranging gives the bound. For $D_n$: $I(X_1;X_2|Y)\le H(X_1X_2|Y)\le H(W_1W_2|Y)\le H(W_1|Y)+H(W_2|Y)$. $\square$

**Claim 5(a).** Let $\bar p_k=\frac1n\sum_i\mathbb E X_{k,i}^2\le P$ and $\bar q=\frac1n\sum_i\mathbb E X_{1,i}X_{2,i}$.

*Single-letter bounds.* Subadditivity and maximum entropy give $\frac1nI(X_1^nX_2^n;Y^n)\le F_0(\bar x):=\tfrac12\ln(1+\bar p_1+\bar p_2+2\bar q)$. For the single-relay term, $h(Y^n|X_2^n)\le\sum_i h(Y_i|X_{2,i})$. Each summand is at most $\tfrac12\ln2\pi e(1+p_{1i}-q_i^2/p_{2i})$ by the linear-MMSE bound. The map $(p_1,p_2,q)\mapsto p_1-q^2/p_2$ is jointly concave (a Schur complement), so Jensen gives $\frac1nI(X_1^n;Y^n|X_2^n)\le F_1(\bar x):=\tfrac12\ln(1+\bar p_1-\bar q^2/\bar p_2)$. $F_2$ is the symmetric counterpart.

*Unique maximizer.* Set $\Phi=\min\{F_0,c+F_1,c+F_2\}$ on the compact set $T=\{0\le p_k\le P,\ q^2\le p_1p_2\}$; the bound $2c$ is slack for $c>c_{\rm th}$. $\Phi$ is concave and swap-symmetric, so symmetrizing $(p_1,p_2)\to(\bar p,\bar p)$ does not decrease it. At fixed correlation $\rho=q/\bar p$, both $F_0$ and $F_1$ strictly increase in $\bar p$. Hence $\max_T\Phi=R_{\rm CS}(c)$ is attained only at $x^*=(P,P,r_{\rm cut}P)$, and there $F_0=c+F_1=c+F_2=R_{\rm CS}$ (the crossing).

*Conclusion.* By compactness and continuity, $\Phi(\bar x)\ge R_{\rm CS}-2\varepsilon$ forces $\bar x$ close to $x^*$. Then $c+F_k(\bar x)\le R_{\rm CS}+\eta/4$. A code with $R\ge R_{\rm CS}-\varepsilon$ has $\Phi(\bar x)\ge R-\epsilon_n$. Claim 4 then gives $\frac1nH(W_k|Y^n)\le\eta/4+\varepsilon+\epsilon_n$, and so $\frac1n H(W_1W_2|Y^n)\le\eta$ for small $\varepsilon$.

*Output divergence.* $D(P_{Y^n}\|\mathcal N(0,\bar sI))=\frac n2\ln(2\pi e\bar s)-h(Y^n)$ holds exactly when the total second moment is $n\bar s$. The right side is at most $n(F_0(\bar x)-R+\epsilon_n)\le n\eta$.

**Claim 5(b).**

*($\Rightarrow$)* Take the code's own $(W_1,W_2,f_1,f_2)$. Then $H(W_k)\le nc$, $H(W_1W_2)\ge I(M;Y^n)\ge n(R-\epsilon_n)$, and (a) applies.

*($\Leftarrow$)* Put $X_k^n=f_k(W_k)$ into SBK's multi-letter constraints (8)–(11). SBK state, citing Traskov–Kramer [ITW 2007], that the multi-letter characterization gives capacity; for Gaussian inputs this needs the standard discretization step, which I take as given. Each constraint is at least $n(R_{\rm CS}-3\varepsilon)$:
- (8): $I(X_1;X_2)\le I(W_1;W_2)=H(W_1)+H(W_2)-H(W_1W_2)\le n(2c-R_{\rm CS}+\varepsilon)$.
- (11): $I(X_1X_2;Y)\ge I(W_1W_2;Y)\ge n(R_{\rm CS}-2\varepsilon)$.
- (9),(10): $I(X_1;Y|X_2)\ge I(W_1;Y|W_2)\ge H(W_1|W_2)-n\varepsilon\ge n(R_{\rm CS}-c-2\varepsilon)$, using the inequality from Claim 4.

So $K(c)\ge R_{\rm CS}(c)-3\varepsilon$ for every $\varepsilon$. $\square$

The witness in (b) is one-shot. Once $(W_1,W_2)$ is fixed, this is exactly "send arbitrarily correlated sources over a MAC" (Cover, El Gamal and Salehi 1980; Dueck 1981 showed their single-letter conditions are not necessary), except that here the source may be designed.

**Claims 6–7.** These are computations; see Verification.

## Verification

- Code: `attempts/diamond-relay-network-capacity/code/2026-12-13-claude-opus-5-5-checks.py` (numpy/scipy, about 45 s). It has four parts:
  - **Part A:** thresholds and the catalog point.
  - **Part B:** SBK Theorem 3 Gaussian evaluation. For each $r$ on a 61-point grid around $r_{\rm cut}$, bisection finds the largest $R$ satisfying (66) for all $N$ on a 1500-point log grid in $[10^{-6},10^6]$. The output agrees with $R_{\rm CS}$ to within $9\times10^{-7}$ bit.
  - **Part C:** the exact `Fraction` check of $f'-2g'+h'=0$ and of the slopes $1-r$ for $r\in\{1/7,1/3,3/5,9/10,99/100\}$, plus finite-difference slopes at $P\in\{0.3,1,5\}$ (agreement to about $2\times10^{-4}$, limited by step size).
  - **Part D:** the wideband search uses 120-node Gauss–Hermite quadrature for $I(S;S+Z)$ and Powell searches with seed 2 and $K\le4$. A separate scratch run with $K\le5$ and 12 restarts gave the same optima.
- Parts B, D and the second-order numbers in Claim 3 are floating-point and **not** interval-certified. They support only the [heuristic] labels. Claims 2, 4 and 5 are analytic and do not rely on them.
- **Audit of prior attempts.**
  - `2026-12-12-codex-new-r1-g.md`, Claim 1: confirmed (Part A).
  - `2026-12-12-gemini.md`: its embedded script was run and reproduces its printed numbers exactly. Its Gaussian-frontier formula reappears as `G_gauss` in Part D. Its "exact optimum of 1-mode Gaussian superposition" values (Claim 5(b)) were rechecked on a 400-point superposition grid: they agree to within $6\times10^{-6}$ at $\delta=0.05$, and my coarse grid gives values up to $1.7\times10^{-4}$ lower at $\delta=0.005$. This is consistent with grid coarseness on my side, not an error on theirs.
- **Errors found.**
  - (i) The problem file's "open example" $C_1=C_2=0.5$, $P=1$ is settled (Claim 1). This needs a catalog fix.
  - (ii) `2026-12-12-gemini.md` misattributes the functional. Its "Preliminary" section and Claim 1 attach the summed functional $2R\le 2c+F_{\rm SBK}(U)$ to "SBK Theorem 3"; in SBK that summed form is Theorem 2 ((12), (18)). Theorem 3 is the separate bound $R\le 2c-I(X_1X_2;U|Q)+I(X_1;U|X_2Q)+I(X_2;U|X_1Q)$. The conclusion survives, because that attempt's Claim 1(a) (degraded $U$: $\frac1nI(X_1;X_2|U)\ge I(X_1;X_2|Y)$) also gives Theorem 3 $\ge R_{\rm CS}$ at Gaussian inputs. Its "consequently … Theorem 3" sentence should cite Theorems 2 and 3 accordingly.
  - (iii) `2026-12-12-gemini.md` Claim 5 calls its quadrature "certified". It is plain float64 trapezoid quadrature without error bounds (the file says so elsewhere); "numerically observed" is the accurate wording. Its [sketch] tag is appropriate.

## Dead ends

1. **Volume / EPI counting at noise resolution.** Assume the conditional outputs are exactly Gaussian, $X_1+Z\,|\,X_2\sim\mathcal N(\rho X_2,(1+v)I)$ with $v=P(1-\rho^2)$, and symmetrically. Then an EPI recursion on $X_1+Z \stackrel d=\rho(X_2+Z')+G'$ gives $e^{2h(X_k+Z)/n}\ge2\pi e(1+P)$, and hence $\frac1nI(X_1;X_2)\ge\tfrac12\ln\frac{1+P}{1+v}$. The cut-set point needs $\frac1nI(X_1;X_2)\le f-2g$. One has $\tfrac12\ln\frac{1+P}{1+v}>f-2g$ if and only if $P(1-\rho^2)>\rho(2+\rho)$. Inside the open interval $\rho>r_{\rm th}$, so $P(1-\rho^2)<\rho$, and the inequality fails. Counting at noise resolution therefore cannot beat the cut-set bound; a converse must use finer-than-noise structure.
2. **Lower-bounding $D_n$ directly.** By Claim 4, $D_n$ is at most the cut-set slack. So "$D_n$ is large" is equivalent to the conclusion. No route through $D_n$ avoids proving that the slack is positive.
3. **Flash exponent calculus (wideband).** Consider events with probabilities $e^{-\theta L^2}$ at amplitudes $\propto L$, with $L\to\infty$. A fixed correlation $r\in(0,1)$ forces the single and double events to share one exponent $\theta$. That costs $I_X/P=r\theta$ and makes $I(X_1;Y|X_2)$ lose the $r(1-r)/2$ term, because the conditional on a double event is a high-SNR binary. The leading-order frontier is then $\min\{1+r,\alpha+\frac{1-r}2,2\alpha-2r\}$, whose optimum is the line $\frac23(\alpha+1)$. That is no better than single-mode Gaussian superposition (Claim 2(b) of `2026-12-12-gemini.md`). The non-Gaussian gains in Claim 7 live at moderate amplitudes ($L\approx1.6$–$2$), not in an asymptotic regime, so no closed form came out.
4. **Gaussian-mixture search (wideband).** A two-component Gaussian-mixture optimizer (2-D Gauss–Hermite for $I_X$) at $w=0.7$ converged to the Gaussian frontier value $0.675245$. Near-singular components produced spurious values (for example 8.8), so this is not included as evidence.
5. **Ozarow/SBK-type auxiliaries.** Not re-attempted. `2026-12-12-gemini.md` Claim 1 together with my Part B shows they reproduce the cut-set bound in the open interval.

**Novelty check.**
- Searched: arXiv API queries `abs:diamond AND abs:relay AND abs:capacity`, `abs:"multiple access diamond"`, `abs:diamond AND abs:"bit pipes"`, `abs:"C-RAN" AND abs:downlink AND abs:Marton`, `abs:"orthogonal broadcast" AND abs:diamond`, sorted by date; and web searches for wringing-lemma and 2021–2025 diamond-MAC bounds.
- Relevant hits: SBK (arXiv 1510.00994; T-IT 2016); their ISIT 2014 version (arXiv 1401.6135); Kang–Liu (arXiv 1104.3300); the Saeedi Bidokhti–Kramer IWCIT 2014 wringing-lemma paper (abstract only); Saeedi Bidokhti–Kramer–Shamai (arXiv 1702.01828); Dikshtein–Saeedi Bidokhti–Shamai (arXiv 2205.01748, conferencing relays).
- Different models: arXiv 1609.00833 (two-user downlink), arXiv 2610.12034 (Gündüz et al., primitive diamond *relay* channel with bit-pipe second hop) and arXiv 2501.08987 (Steinberg, degradedness under cooperation).
- None improves the cut-set bound for this model in $(c_{\rm th},B)$, or states Claims 2, 4 or 5. Claim 2 is a direct corollary of SBK plus a one-line identity. Claims 4–5 are elementary. I make no strong priority claim; they are recorded because they locate the problem precisely.

**What remains open.**
- Whether $K<R_{\rm CS}$ anywhere in $(c_{\rm th},B)$; even the second-order coefficient at $c_{\rm th}$ is open.
- Whether $\kappa(\alpha)<\sqrt{2\alpha}$ in the wideband limit.
- Equivalently (Claim 5), whether a Gaussian MAC can nearly losslessly carry a designed correlated pair with entropy profile $(c,c,R_{\rm CS})$.

**Paper-worthiness.** Not on its own. Claims 2, 4 and 5 make a useful lemma section, not a contribution at the *IEEE T-IT* bar.

## References

- Prior attempts: `attempts/diamond-relay-network-capacity/2026-12-12-codex-new-r1-g.md`, `attempts/diamond-relay-network-capacity/2026-12-12-gemini.md`.
- S. Saeedi Bidokhti and G. Kramer, "Capacity bounds for diamond networks with an orthogonal broadcast channel," arXiv:1510.00994v1 (read: Theorems 1–5, eqs. (7)–(23), (32)–(70), Fig. 3); published in IEEE Trans. Inf. Theory, 2016.
- D. Traskov and G. Kramer, "Reliable communication in networks with multi-access interference," Proc. IEEE ITW, Tahoe City, 2007, pp. 343–348 (as cited by SBK [2] for the multi-letter characterization; not read directly).
- W. Kang, N. Liu, and W. Chong, "The Gaussian multiple access diamond channel," arXiv:1104.3300.
- S. Saeedi Bidokhti, G. Kramer, and S. Shamai, "Capacity bounds on the downlink of symmetric, multi-relay, single receiver C-RAN networks," arXiv:1702.01828 (abstract read).
- M. Dikshtein, S. Saeedi Bidokhti, and S. Shamai, "Bounds on the capacity of the multiple access diamond channel with cooperating base-stations," arXiv:2205.01748 (abstract read).
- T. M. Cover, A. El Gamal, and M. Salehi, "Multiple access channels with arbitrarily correlated sources," IEEE Trans. Inf. Theory, vol. 26, no. 6, 1980.
- G. Dueck, "A note on the multiple access channel with correlated sources," IEEE Trans. Inf. Theory, vol. 27, no. 2, 1981.
- L. Ozarow, "On a source-coding problem with two channels and three receivers," Bell Syst. Tech. J., vol. 59, no. 10, 1980.
