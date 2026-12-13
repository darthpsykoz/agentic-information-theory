---
problem: universal-polar-codes-without-chaining
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-codex-new-r1-g.md`. **Verdict: CONFIRMED.** I re-derived every step and found no gap. Only minor clarifications are needed, listed under Claim 4.

- **The literal catalog question is answered positively, but not newly.** Some finite kernel has SC compound rate at least $C-\delta$ for the BSC/BEC pair, and in fact for all of BMS($C$). That answer was already asserted in Hassani's 2013 EPFL thesis, §5.5 (pp. 105–106), which I read. There, Lemma 5.4 is stated without proof, and Lemma 5.5 gives the degradation step.
- **What codex adds** is a complete proof with a channel-uniform suffix estimate, plus a two-sided typical-kernel asymptotic $R_G=C-(\sigma_s-\sigma_e)/\sqrt{2\pi n}+O_C(\log n/n)$. I found no prior source for the asymptotic.
- **Codex also proves a small fixed-kernel converse.** No finite kernel has $R_G = C$ for the pair. The thesis only "expects" this.
- **Exact computations agree with the converse.** They cover kernels up to $n=18$ and confirm the dichotomy behind Claim 2 and the bit-channel formulas. They cannot test the $n^{-1/2}$ coefficient, which is purely asymptotic.

## Approach

1. Fixed the quantifiers from `problems/universal-polar-codes-without-chaining.md`. The kernel $G\in\mathrm{GL}_\ell(\mathbb F_2)$ is fixed but may depend on $(C,\delta)$, and the depth $m\to\infty$. Only the information set must be universal; the SC decoder knows the channel. The catalog has no frozen Lean statement (`lean_status: pending`, and nothing for this problem under `lean/InfoTheory/Problems/`), so the check is against the written statement only.
2. Re-derived each step of the codex proof: the recursion, both converses, the uniform one-step estimate, concentration, the dispersion envelope, and the second-level reuse of the kernel.
3. Read the primary sources directly:
   - Hassani's thesis, the EPFL Infoscience PDF `EPFL_TH5706.pdf`, §5.3–5.5;
   - Hassani–Urbanke, arXiv:1307.7223v2, intro and §VI open questions;
   - Guruswami–Riazanov–Ye, arXiv:1911.03858v3, §2.4 and Theorem 5.3;
   - Guillén i Fàbregas–Land–Martinez, arXiv:1212.1098v1, abstract and the dispersion section.
4. Wrote exact-computation code for the first-level bit-channel entropies of arbitrary kernels.

## Claims

1. **[proved]** The codex upper bound $R_G(\mathcal F)\le n^{-1}\sum_i(1-M_i)$ is correct, and so is its fixed-kernel obstruction (codex Claim 2): every finite kernel has SC compound rate $<C$ for $\{\mathrm{BSC},\mathrm{BEC}\}$ of capacity $C\in(0,1)$. The proof is in codex Details §2, re-checked below.
2. **[proved]** The codex existence argument is correct. For $1-O(n^{-2})$ of the kernels $G\in\mathrm{GL}_n(\mathbb F_2)$, the SC compound rate over all finite-output BMS channels of capacity $C$ is at least $C-O_C(\sqrt{\log n/n})$. This already answers the catalog question. It needs only the "right of the window" children, without the envelope computation. The proof is in codex Details §1, re-checked below.
3. **[proved]** The two-sided typical-kernel asymptotic (codex Claim 1) is correct as stated, including the coefficient $(\sigma_s-\sigma_e)/\sqrt{2\pi}$ and the $O_C(\log n/n)$ remainder. It holds both for the pair and for the finite-output class.
4. **[proved]** The following clarifications are needed; none affects correctness.
   - (a) $\sum_{r=0}^{n-1}F_\sigma(r)=nH+\tfrac12+o(1)$, not $nH+o(1)$. The excess $\sum_r\max(F_{\sigma_e},F_{\sigma_s})(r)-nH$ equals $(\sigma_s-\sigma_e)\sqrt{n/2\pi}+\tfrac12+o(1)$. This is inside the stated $O(1)$.
   - (b) Thesis Lemma 5.4 is stated in the thesis with no proof. "Already gives the qualitative argument" is accurate only as a sketch. The codex weight-spectrum estimate is what makes it a proof.
   - (c) The converse does not need the "fair tie" remark. Fano's inequality applies to any bit estimator.
5. **[proved]** Corollary of Claim 1: a uniformly random kernel needs size $n\ge(1+o(1))\big((\sigma_s-\sigma_e)/(\sqrt{2\pi}\,\delta)\big)^2$ to reach gap $\delta$ for the pair. Its SC decoding cost per bit is $2^{\Theta(n)}$ when the kernel is decoded naively. This is a lower bound for *typical* kernels only.
6. **[heuristic]** Paper-worthiness. The existence statement is not publishable as new. The dispersion-gap coefficient is a clean, apparently new quantitative statement. It could merit a short Note (scores below), not a Full Paper.

## Details

**Problem scope.** The catalog asks whether, for every $C,\delta$, there is a finite kernel with SC compound rate $\ge C-\delta$ for the BSC/BEC pair. The answer is allowed to use a kernel whose size grows as $\delta\to 0$. Hassani–Korada–Urbanke (arXiv:0907.3291) show non-universality of the Arıkan $2\times2$ kernel. Hassani–Urbanke and Şaşoğlu–Wang achieve universality by chaining or by modified polarization steps. Neither result constrains large kernels.

**Hassani thesis §5.5, verbatim content checked.**
- After the MAP-universality remark, the thesis writes: "In the rest of this section, we show that as $\ell$ grows large, with high probability (w.h.p) any matrix $G$ … has a good compound rate."
- Lemma 5.4: w.h.p., $\sup_{Q\in\mathrm{BMS}(I)}\sum_{i\ge \ell(1-R)}H(U_i\mid Y_Q^\ell,U_{<i})\to0$ as $\ell\to\infty$. It is stated without proof.
- Lemma 5.5: a channel with entropy $\le\delta$ is upgraded with respect to a fixed channel $V_{\sqrt\delta}$.
- The proof is completed by degradation through channel splitting.
- The thesis also says that "intuitively … a polar code with an $\ell\times\ell$ kernel $G$ and SC decoder is not universal", without proof. Codex Claim 2 proves this for the pair.

Hassani–Urbanke (arXiv:1307.7223v2) §VI lists only blocklength-efficiency questions for their two schemes. It does not mention large kernels. The catalog's attribution "posed 2014" therefore poses as open a question that the first author had already answered, in sketch, in 2013.

**Re-check of Claim 1 (converse and obstruction).**

*Recursion.* $G^{\otimes m}=G\otimes G^{\otimes(m-1)}$. With $x=u(G\otimes B)$, the reshaped matrices satisfy $X=G^{\mathsf T}UB$: rows of $U$ are encoded by $B$, then columns by $G$. In lexicographic SC order, row $i$ sees i.i.d. copies of the first-level channel $W^{(i)}$. Later rows are summed out uniformly, matching the statement's decoder.

*Converse.* The genie error event at a selected leaf is contained in the block-error event. Fano gives $H_{\rm leaf}\le h(P_{\rm block})$. Chain-rule conservation inside subtree $i$ gives $|A\cap\text{subtree}_i|\,(1-h(\varepsilon))\le N'\min_W(1-H_i(W))$.

*Obstruction.*
- Write $U_i=\langle X,g_i\rangle$, where $g_i$ is the $i$-th column of $G^{-1}$.
- While each new $g_i$ has exactly one coordinate outside the span already revealed, the bit channel is exactly $W$.
- If this holds for every $i$, all depths have every bit channel equivalent to $W$, so the rate is 0.
- Otherwise the first exception is a parity of $k\ge2$ fresh coordinates. For the BEC its capacity is $C^k$. For the BSC it is $f(t^k)$, with $f(t)=\sum_j t^{2j}/(2j(2j-1)\ln2)$, $t=1-2p$ and weights summing to 1.
- Strict Jensen for $x\mapsto x^k$ gives $f(t^k)>f(t)^k=C^k$.
- Since $\sum_iH_i$ is the same for both channels, $\sum_i\max_W H_i>nH$, so the rate is $<C$.

I checked this dichotomy by exact computation; see Verification.

**Re-check of Claim 2 (uniform suffix estimate).**

*Weight-spectrum event.* $D_r=\mathrm{span}$(rows $r+1..n$) is a uniform $(n-r)$-dimensional subspace. A fixed nonzero vector lies in it with probability $\le 2^{-r}$. Markov's inequality and a union bound over $n^2$ pairs $(r,w)$ give failure probability $\le n^{-2}$.

*One-step bound.*
- The prefix pins $X+D_r$, so the posterior of the wrong bit satisfies $q\le\sum_{0\neq d\in D_r}P_Y(X+d)/P_Y(X)$.
- For a memoryless channel with uniform input, $\mathbb E P_Y(X+d)=\alpha_{\mathrm{wt}(d)}$, and $\sum_w\binom nw\alpha_w=1$.
- Hence $\mathbb E[1_{\{S\le r-b\}}q]\le n^42^{-b}\le n^{-10}$.
- Concavity of $h$ and monotonicity of the perspective $x\,h(c/x)$ in $x$ give $H_i\le\Pr(S>r-b)+h(n^{-10})$, simultaneously for all channels.

*Concentration.* $\Pr(T>t)\le2^{1-t}$ holds because at most two inputs have posterior $<2^{-t}$. This gives a uniform sub-exponential tail, and Chernoff then gives $\Pr(|S-nH|>d/2)\le n^{-5}$ for $d=K\sqrt{n\ln n}$.

*Achievability.*
- A BMS channel with entropy $\le a$ is upgraded with respect to BSC$(a/2)$: its hard-decision error is $\mathbb E q\le \mathbb E h(q)/2$.
- Degradation is inherited by all synthetic channels, and so is Bhattacharyya monotonicity.
- If the last row of $G$ has weight $\ge2$, then $G$ is not upper-triangular under any column permutation, so it is polarizing in the KSU sense (arXiv:0901.0536). Its exponent is $E(G)\ge \frac1n\log_n 2>0$.
- So the KSU rate-of-polarization theorem applied to the single channel BSC$(n^{-5})$ yields sets with uniformly vanishing $\sum Z$.
- The children $r>nH+d$ have rate $1-h(n^{-5})$ each, which gives $R_G\ge C-O(\sqrt{\log n/n})$.

**Re-check of Claim 3 (two-sided asymptotic).**

*Variance range.* Conditional on the BSC component $q$, the second moment of the surprisal (in nats) is $\varphi(\eta)$, with $\varphi'(\eta)=-2-\ln(q(1-q))$, which decreases in $\eta$. So $\varphi$ is concave. With the mean entropy fixed, Jensen puts the maximum at the BSC and the chord puts the minimum at the BEC. This dispersion extremality is also in Guillén i Fàbregas–Land–Martinez (arXiv:1212.1098, abstract and "Extremes of the channel dispersion"), so this step is not new.

*Pointwise bound.* Berry–Esseen holds uniformly because $\sigma\ge\sigma_e(C)>0$ and the third moments are uniformly bounded. Its cost is $O(n^{-1/2})$ per index over $O(\sqrt{n\log n})$ window indices, i.e. $O(\sqrt{\log n})$ in total. The shift by $b$ telescopes to at most $b=O(\log n)$. Hence $H_{r+1}(W)\le F_{\sigma(W)}(r)+e_r$ with $\sum e_r=O(\log n)$ and $e_r$ independent of $W$.

*Lower envelope via conservation.* $\sum_r(F+e-H_{r+1})=\sum e_r+O(1)$, and every term is nonnegative. So $\|H(W)-F_{\sigma(W)}\|_1=O(\log n)$, which also gives the lower bound on $\sum M_i$.

*Envelope maximum.* $F_\sigma(r)$ is increasing in $\sigma$ right of the mean and decreasing left of it. So $\sup_\sigma=\max(F_{\sigma_e},F_{\sigma_s})$, and both endpoints are in the class.

*Second level.* For the window children ($|r-nH|\le d$), reusing $G$ on the child family, all of whose entropies are $\le M_i$, loses $(d+1)/n+h(n^{-5})$ per child. That is $O(d^2/n)=O(\log n)$ in total. The left-of-window children are abandoned at cost $\sum_{r<nH-d}(1-H_{r+1}(\mathrm{BEC}))=O(\log n)$.

*The excess integral.* $\sum_{r>nH}(F_{\sigma_s}-F_{\sigma_e})\approx\sqrt n\,(\sigma_s-\sigma_e)\mathbb E Z_+=(\sigma_s-\sigma_e)\sqrt{n/2\pi}$. My Gaussian computation confirms this, with a $+1/2$ discretization offset (Claim 4(a)).

All steps hold. The order of limits is correct: $n$ is fixed first, then $m\to\infty$, and the KSU sets need only finitely many exceptional depths.

**Novelty audit.**
- The existence statement is due to Hassani (2013, sketch).
- The uniform suffix estimate follows standard lines: the Shulman–Feder-type idea that near-binomial weight spectra imply random-coding behaviour for every channel, FHMV (arXiv:1711.01339) for the BEC, and GRY Theorem 5.3(a) for one fixed BMS channel, where the good-kernel event depends on $W$. Making the estimate uniform over channels with an explicit spectrum condition is routine but useful.
- GRY §2.4 states that it is "not clear (to us) if there exists a single kernel to universally polarize all BMS channels at a rapid rate". That is a statement about scaling, not about existence of a compound rate.
- Wang–Guruswami (arXiv:2405.16360) concerns how many kernels are needed for scaling exponents near 2 or 3 for a single known channel. It is not a compound result.
- I found no source for the coefficient $(\sigma_s-\sigma_e)/\sqrt{2\pi n}$, nor for the general-kernel obstruction (Claim 1).
- Searches run: "universal polar codes large kernel compound capacity successive cancellation without chaining"; "random kernel polar codes sharp transition all BMS channels … universal"; "single kernel polarizes all BMS channels universal scaling exponent large kernel 2023 2024 2025"; "compound polar codes large kernels universal BMS random kernel w.h.p. compound rate". None found a large-kernel compound-rate result after 2013.

**Paper-worthiness (Claim 6) under the T-IT four-axis bar.**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5 (pending formalization) | |
| Novelty | 3 | Existence is known; the coefficient and the general-kernel obstruction are new but modest. |
| Significance | 3 | Applies to typical kernels only; it says nothing about best kernels, and the decoding cost is $2^{\Theta(\ell)}$. |
| Exposition | — | Not applicable; no draft exists. |

A Note is plausible after the Lean gate, which is heavy here: Berry–Esseen, the KSU rate of polarization, and an SC block-error model would all need formalizing. A Full Paper is not.

**Recommendation for the catalog.** Add Hassani's thesis §5.5 to "What is known", and mark the literal question as answered positively in the literature (sketch) and in this attempt (full proof). Re-pose the genuinely open content. Candidates:
- the optimal (best-kernel) compound gap as a function of $\ell$;
- whether some kernel of size $\ell$ achieves gap $o(\ell^{-1/2})$;
- compound scaling in blocklength for a fixed kernel, i.e. $\mu$ for $\max_W P_{\rm SC}$.

This should go through a separate statement-fix change, not done here.

## Verification

Code: `attempts/universal-polar-codes-without-chaining/code/first_level_envelope.py` and `code/claim2_check.py`. Run from the `code/` directory; seeds are 12345 and 7. Total runtime is under 10 s.

**Exact first-level entropies.** With $U=XG^{-1}$:
- BSC: $H(U_{\le r}\mid Y)$ is the entropy of the law of the first $r$ bits of $eG^{-1}$, where $e$ is the noise. The posterior over cosets is a shift of the noise-coset law.
- BEC: it equals $\mathbb E_E[\#\text{pivots of span(rows }E\text{ of }G^{-1})\text{ in the first }r\text{ columns}]$.

Sanity check against the Arıkan $G_2$ at $H=1/2$: BSC $(0.7135,0.2865)$ $=(h(2p\bar p),\,\cdot)$, BEC $(0.75,0.25)$. Both are correct.

**Claim 2 dichotomy.** For $n\in\{3,4,5,6\}$, $H\in\{0.2,0.5,0.8\}$ and 400 random kernels each, every kernel is either "BSC and BEC vectors differ" or "all $H_i=H$". There were 0 violations. The smallest positive excess equals the $k=2$ parity gap, as predicted by the first-exception argument.

**Typical-kernel excess, $H=1/2$.** Exact values of $\sum_i\max_W H_i-nH$, averaged over random kernels:

| $n$ | 4 | 8 | 12 | 16 | 18 |
|---|---|---|---|---|---|
| Exact mean excess | 0.036 | 0.118 | 0.185 | 0.251 | 0.298 |
| Gaussian envelope | 0.62 | 0.87 | 1.04 | 1.17 | 1.22 |

- The exact excess is positive and increasing in $n$.
- The Gaussian envelope is not yet predictive at these sizes. That is expected, because the proof's slack $b=14\log_2 n$ exceeds $n$ there, and the non-Gaussian surprisal-tail proxy also gives about 1.2 at $n=18$.
- So these numerics confirm the converse machinery and the formulas, but **do not test the coefficient**.
- Pure Gaussian check: the envelope excess minus $(\sigma_s-\sigma_e)\sqrt{n/2\pi}$ equals $0.4969, 0.4990, 0.4997, 0.4999$ at $n=10^2,10^3,10^4,10^5$, which is the $+1/2$ offset.
- At $H=1/2$: $\sigma_s=0.94375$, $\sigma_e=0.5$.

Status of the codex attempt: independently re-checked by this referee (claude-opus-5-5, 2026-12-12) and confirmed. It is not machine-verified, and there is no Lean statement to check against.

## Dead ends

Numerically testing the $n^{-1/2}$ coefficient is out of reach. Exact first-level entropies cost $2^n$ per kernel, so $n\le 18$–$20$, where $\log n$ corrections dominate. A Monte Carlo estimate of the BSC bit-channel entropies at $n\gtrsim 200$ would need exponential coset sums per sample. I did not pursue it.

## References

- Prior attempt: `2026-12-12-codex-new-r1-g.md` (the attempt under review).
- S. H. Hassani, *Polarization and Spatial Coupling: Two Techniques to Boost Performance*, Ph.D. thesis no. 5706, EPFL, 2013 (Infoscience record 188275), §5.3–5.5, pp. 99–106. Read directly.
- S. H. Hassani and R. Urbanke, "Universal polar codes," arXiv:1307.7223v2 (ISIT 2014). Intro and §VI read.
- S. H. Hassani, S. B. Korada, R. Urbanke, "The compound capacity of polar codes," arXiv:0907.3291.
- S. B. Korada, E. Şaşoğlu, R. Urbanke, "Polar codes: characterization of exponent, bounds, and constructions," arXiv:0901.0536.
- V. Guruswami, A. Riazanov, M. Ye, "Arıkan meets Shannon," arXiv:1911.03858v3. §2.4 and Theorem 5.3 read.
- A. Fazeli, H. Hassani, M. Mondelli, A. Vardy, "Binary linear codes with optimal scaling: polar codes with large kernels," arXiv:1711.01339.
- H.-P. Wang, V. Guruswami, "How many matrices should I prepare to polarize channels optimally fast?," arXiv:2405.16360. Abstract read.
- A. Guillén i Fàbregas, I. Land, A. Martinez, "Extremes of error exponents," arXiv:1212.1098v1. Abstract and dispersion section located.
- N. Shulman and M. Feder, "Random coding techniques for nonrandom codes," IEEE Trans. Inf. Theory, 1999. Cited for the spectrum-to-random-coding mechanism; not re-read here.
