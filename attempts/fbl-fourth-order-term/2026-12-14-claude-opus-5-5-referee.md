---
problem: fbl-fourth-order-term
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on `2026-12-14-codex-scheduled.md`. I also look at the parts of `2026-12-12-codex-new-r1-c.md` that the report relies on.

**Verdict.**
- **Claim 1 passes.** This is the deterministic partial-covering bound $\liminf h_n\ge e^{-2t}$ for caps of fixed limiting angle.
- **Claim 2 passes for equal-power codes**, under either average or maximal error.
- **Claim 2 for maximal-power codes is conditional.** The extension and the stated decrease relative to the Yavas–Kostina–Effros (YKE) maximal-power constant both depend on the ball-to-sphere transfer (Claim 1 of `2026-12-12-codex-new-r1-c.md`). No independent referee has checked that transfer, and I did not re-prove it. The standard $(n+1)$-dimension lift avoids it, but only gives an improvement over the YKE constant for $P<0.892$.
- **The certificate is correct, and its rounding is correct.**

I reverified $\Delta$ independently in closed form:
$$\Delta=-\ln t_0-2E_1(2t_0)\in[0.0529022638891214,\,0.0529022638891215],$$
where $t_0=0.796812130020\ldots$ is the positive root of $e^{-2t}=1-t$. Hence $0.0528<\Delta<0.0530$ holds as stated, and "more than $0.0529$" is also true.

**Sharpening.** I could not improve the constant within the paper's method; the obstruction is below. I found two structural facts.
1. The same deficit functional, applied to the random-coverage profile $e^{-t}$, equals Euler's $\gamma$ exactly. The whole known bracket $[U-\gamma,U-\Delta]$ therefore has one source: the asymptotic uncovered fraction of the codeword caps.
2. As a consequence, a fixed-angle, non-antipodal analogue of the Hoehner–Kur theorem would settle the equal-power problem with limit $U-\gamma$.

**Recommendation:** draft as a Note, restricted to the equal-power results listed at the end.

## Precise statement audited

Work in nats with $C=\tfrac12\ln(1+P)$, $V=P(P+2)/(2(1+P)^2)$ and $z=\Phi^{-1}(\varepsilon)$, so that $Q^{-1}(\varepsilon)=-z$. Set $L_n=nC+\sqrt{nV}z+\tfrac12\ln n$.

Let $j_n$ be the $\varepsilon$-quantile of $J=-\ln v_n(S)$. This is Shannon's 1959 cone (sphere-packing) converse for equal-power codes: $\varepsilon\ge F_n(\ln M)$. Its expansion is $j_n=L_n+U(P,\varepsilon)+o(1)$, with $U$ as displayed in the attempt.

In YKE's notation, $U=S(P)z^2+\bar B(P)-\tfrac12[\ln(1+P/2)-P/(P+2)]$, where $\bar B(P)=\frac{P(3+P)}{3(1+P)(2+P)}+\tfrac12\ln(2\pi V)$ is the maximal-power constant of Theorem 5 / (94). I checked this algebra by hand: the constant parts differ by $-P/(2(P+2))$, and the $\tfrac12\ln(2\pi V)$ term splits off $\tfrac12\ln(1+P/2)$.

YKE (v3, in their discussion of Theorem 5) call Shannon's cone converse "the tightest known converse bound under the equal-power constraint." The claim being audited is
$$\limsup_n(\ln M^*(n,\varepsilon,P)-j_n)\le-\Delta.$$
This is a decrease of the best known equal-power converse constant from $U$ to $U-\Delta$. The quantity $\Delta$ does not depend on $(P,\varepsilon)$, so the improvement is the same at every SNR and every error level. The $o(1)$ convergence is pointwise in $(P,\varepsilon)$, not uniform, and the result is purely asymptotic. The covering construction converges slowly: check (B) below shows an $n^{-1/4}$ rate. No finite-$n$ statement is made or supported.

## Per-claim verdicts

### Claim 1: PASS

I checked each step.

- **Uniformity of $U'$.** The joint law of $(U,G)$ is rotation-invariant, so $U'$ is uniform.
- **Norm event.** Conditional on $U$, $\|G\|^2\sim\chi^2_{n-1}$. The level $n-n^{3/4}$ is about $n^{1/4}/\sqrt2$ standard deviations below the mean, so its probability is $o(1)$.
- **Membership implication.** This step needs $c_n>0$, which holds since $c\in(0,1)$. On the norm event,
$$x_i\cdot U'\ge c_n\ \Rightarrow\ x_i\cdot U+(a/n)\,x_i\cdot G\ge c_n\|U+aG/n\|\ge b_n.$$
- **Identity (2).** Use $\lambda^2(1-c^2)=\lambda c$, and integrate $u\mapsto\lambda e^{-\lambda u}$ over $[w,\infty)$ for real $w$ to get $e^{-\lambda w}$. Domination comes from log-concavity, $f_n(c_n+u/n)/f_n(c_n)\le e^{-\lambda_n u}$, valid globally for both signs of $u$, together with $Q(|u|/a)$ on $u<0$. This is correct.
- **Bound on $E_n$ and the Šidák step.** On $E_n$ the thresholds exceed $ca/8>0$. Šidák's inequality (1967, Theorem 1) applies to centred, possibly singular, Gaussian vectors with symmetric slabs. This is the same tool Hoehner–Kur use (their Lemma 1). The steps that follow are correct and give $h_n\ge\mathbb E[\mathbf 1_{E_n}\prod(1-2p_i)]-o(1)$:
  - the convexity bound $1-2p\ge e^{-k_ap}$ on $[0,q_a]$;
  - Jensen's inequality conditional on $E_n$;
  - replacing $\mathbb E[\mathbf 1_{E_n}\sum p_i]$ by the larger $\mathbb E\sum p_i$;
  - monotonicity of $x\mapsto x e^{-kT/x}$.
- **Order of limits.** Taking $n\to\infty$ first and then $a\to\infty$ is legitimate, because the bound holds for every fixed $a$.
- **Multiplicities and arrangement.** Repeated centres and arbitrary arrangements are allowed.

I found no gap. My numerical sanity checks are in `code/referee_cap_lemma.py`.
- (A) Identity (2) holds to $10^{-15}$ for 12 pairs $(c,a)$.
- (B) The ratio $\mathbb E p_i(U)/v_n(c_n)\to1$. After the predicted $n^{-1/4}$ correction $\exp(\lambda c a^2 n^{-1/4}/2)$, the ratio is $1\pm2\times10^{-6}$ at $n=10^8$.
- (C) The tail limit (1) holds to $10^{-6}$ at $n=10^7$.
- (D) As $a$ grows, $k_a\to2$ and the finite-$a$ bound increases to $e^{-2t}$.

These checks test the computations, not the theorem.

### Claim 2, equal power (average and maximal error): PASS

**The identity (4)** is an exact identity. The ML decoder for equal-power codes takes the maximum cosine. The directional likelihood ratio $\psi$ increases in the cosine. The success probability is $\frac1M\int g_n\,dA_n$, and integration by parts has zero boundary terms.

I confirmed (4) independently by Monte Carlo (`code/referee_coverage_identity_mc.py`, with $n=4$, $P=1$, $M=6$, and $4\times10^6$ samples):

| Quantity | Value |
|---|---|
| Simulated $\varepsilon_{\rm ML}-F_n(\ln M)$ | $0.08510$ |
| Stieltjes integral $\frac1M\int D_n(-dg_n)$, from simulated coverage | $0.08486$ |
| Standard error of the difference | $\approx3\times10^{-4}$ |

The minimum of $D_n$ is $\ge0$ up to Monte Carlo error.

**The passage to the limit is correct.** The steps are:
- $c_n(t)\to\sqrt{P/(1+P)}\in(0,1)$;
- $\liminf_n D_n\ge D:=[e^{-2t}-(1-t)_+]_+$ pointwise, using both $A_n\le t$ and Claim 1;
- uniformity on compacts through the 1-Lipschitz increments and a finite mesh;
- interval masses of $-dg_n/M$ obtained from $g_n(t)/M=F_n'(\ln M-\ln t)/t$ and (3) alone, so no $F_n''$ is needed;
- discarding $D_n\ge0$ outside compacts, which is legitimate for a lower bound.

To conclude, pass to a subsequence with $\ln M^*-j_n\to\ell$. Boundedness follows from the cone bound and known achievability. Monotonicity of $F_n$ then gives $\ell\le-\Delta$.

**Ingredient (3)** and the expansion of $j_n$ were not proved in full in the attempt. They are cited from YKE §VI-C and the earlier attempt. I checked both numerically with an independent implementation (`code/referee_cone_constant.py`, mpmath at 40 digits, noncentral-$t$ representation, $n=2000/8000/32000$, extrapolation in $n^{-1/2}$). The five $(P,\varepsilon)$ pairs tested were $(1,10^{-3})$, $(1,0.1)$, $(0.1,0.01)$, $(10,0.5)$ and $(3,0.9)$.

| Quantity | Largest extrapolated error |
|---|---|
| $(j_n-L_n)-U$ | $\le1.0\times10^{-3}$, largest at the slowest case, $P=0.1$; others $\le1.1\times10^{-4}$ |
| $\sqrt n F_n'(j_n)-\phi(z)/\sqrt V$ | $\le2.4\times10^{-4}$ |

Note that $\Delta$ itself does not depend on $U$. $U$ only places the absolute bracket.

### Claim 2, maximal power, and the stated decrease relative to YKE (94)–(96): PASS-after-repair (conditional)

This part uses Claim 1 of `2026-12-12-codex-new-r1-c.md`, the $O(e^{-c\sqrt n})$ ball-to-sphere transfer. That argument is long and delicate: an optimal-code existence step, replacement, a uniform outward derivative proved by contradiction along a family of cells, and a random-thinning gain. It has been checked only by the 2026-12-12 Gemini attempt, not by an independent referee pass, and I did not re-prove it.

So the maximal-power conclusion, and the decrease $\Delta+\tfrac12[\ln(1+P/2)-P/(P+2)]$ relative to YKE's $\bar B(P)$, must be stated as conditional.

The standard alternative is to append one coordinate: a maximal-power code of length $n$ becomes an equal-power code of length $n+1$ with per-symbol SNR $nP/(n+1)$. Applying the paper's bound in dimension $n+1$ gives the maximal-power constant
$$U+\tfrac12[\ln(1+P)-P/(1+P)]-\Delta.$$
- **[sketch]** This step needs Claim 2 uniformly for $P_n\to P$, which the proof supports but does not state.
- **[proved]** By arithmetic, this constant beats YKE's $\bar B(P)$ only when $\Delta>\tfrac12[\ln(1+P)-P/(1+P)-\ln(1+P/2)+P/(P+2)]$, that is, for $P<0.89195$.

**Repair:** state the maximal-power extension as conditional on the ball-to-sphere transfer. Unconditionally, it holds only for $P<0.892$, and only at [sketch] level.

### Certificate: PASS

The attempt's rational certificate reruns and outputs $[0.052840048461,0.052964598999]$. Its logic is sound:
- the alternating Taylor bounds for $e^{-t/8}$ are valid since $t/8\le1$;
- the panel bounds are directed correctly;
- the tail bound $e^{-16}/8\ge\int_8^\infty e^{-2t}t^{-2}dt$ holds;
- rounding is floor for the lower bound and ceiling for the upper bound.

My independent route (`code/referee_delta_interval.py`, Arb ball arithmetic) works as follows:
1. Certify $t_0\in[0.796812130020020046161520937938\pm4.2\times10^{-31}]$ by bisection with signs checked.
2. Derive the closed form. Use $\int_{t_0}^\infty e^{-2t}t^{-2}dt=e^{-2t_0}/t_0-2E_1(2t_0)$ and $\int_{t_0}^1(t-1)t^{-2}dt=1-\ln t_0-1/t_0$, then substitute $e^{-2t_0}=1-t_0$. This gives $\Delta=-\ln t_0-2E_1(2t_0)=[0.05290226388912146905\pm10^{-27}]$.
3. Cross-check by rigorous Arb quadrature, which agrees to $10^{-21}$.

In bits, $\Delta=0.0763218\ldots$, and $\Delta/\gamma=0.0916508\ldots$. The "about nine percent" claim is correct.

The lower bound $0.0528$ is rounded **down**, as it should be. The attempt's printed enclosure contains $\Delta$.

## Independent verification (scripts)

All scripts are in `attempts/fbl-fourth-order-term/code/`. Each was run with the scratch venv (python-flint 0.9.0, mpmath 1.3.0, scipy 1.18.1).

| Script | What it establishes | Status |
|---|---|---|
| `referee_delta_interval.py` | Rigorous Arb enclosure of $t_0$ and $\Delta$ (closed form plus quadrature); exact calibration $\int_0^\infty(e^{-t}-(1-t)_+)t^{-2}dt=\gamma$ | rigorous (interval arithmetic) |
| `referee_cone_constant.py` | $j_n-L_n\to U$ and $\sqrt nF_n'(j_n)\to\phi(z)/\sqrt V$ at 5 $(P,\varepsilon)$ pairs | high-precision numerics, not a proof |
| `referee_cap_lemma.py` | One-cap limits (1), (2), the finite-$n$ ratio, and the $k_a\to2$ limit order | numerics, not a proof |
| `referee_coverage_identity_mc.py` | Exact identity (4) at $n=4$ | Monte Carlo, $\pm3\times10^{-4}$ |

## Sharpening

1. **[proved] Calibration identity.** For any limiting lower bound $h(t)$ on the uncovered fraction, the proof of Claim 2 gives the improvement
$$\Delta_h=\int_0^\infty\frac{[h(t)-(1-t)_+]_+}{t^2}\,dt.$$
For the random-coverage profile $h(t)=e^{-t}$ this equals $\operatorname{Ein}(1)-E_1(1)=\gamma$ exactly: integrate by parts on $[0,1]$, and note $\int_1^\infty e^{-t}t^{-2}dt=E_2(1)$. This is checked in Arb.

   It matches the Euler-constant gap of the independent-uniform spherical ensemble in `2026-12-12-codex-new-r1-c.md`. The whole bracket $[U-\gamma,\,U-\Delta]$ is therefore controlled by one geometric quantity: the asymptotic uncovered fraction of $M$ congruent caps of total area $t$ at fixed angle. The random arrangement gives $e^{-t}$, and Claim 1 gives the lower bound $e^{-2t}$.

2. **[sketch] Conditional resolution.** Suppose every arrangement of congruent caps with fixed limiting angle $c\in(0,1)$ and total area $t$ leaves uncovered fraction $\ge e^{-t}-o(1)$ for each fixed $t$. This would be a fixed-angle, non-antipodal analogue of Hoehner–Kur Theorem 1. Then the proof of Claim 2 applies verbatim with $D=e^{-t}-(1-t)_+$ and gives $\limsup(\ln M^*-L_n)\le U-\gamma$ for equal power. Combined with the spherical-ensemble lower bound $U-\gamma$ of `2026-12-12-codex-new-r1-c.md` (not re-verified here), it would give $\lim_n(\ln M^*-L_n)=U-\gamma$.

   **[conjectural]** I do not claim the covering statement. Hoehner–Kur v4 state that they cannot remove antipodality or reach $N=e^{\Omega(\sqrt d)}$, and structured coverings beat random ones in total-covering density (Dumer), so the conjecture is genuinely uncertain.

3. **Dead end: improving $e^{-2t}$ within the method.**
   - The factor 2 comes from symmetric slabs. Šidák and the Gaussian correlation inequality both need symmetric convex sets.
   - The one-sided product inequality (Slepian) needs nonnegative correlations of the projected centres, which arbitrary arrangements need not have.
   - I also tried, per $U$, splitting the caps between a Šidák part and a union-bound part. This gives $\max_x\{e^{-2x}-(X-x)\}=\max(e^{-2X},1-X)$, since the function is convex in $x$, so the endpoints win. That is no better than the attempt's $\max(e^{-2t},1-t)$ after Jensen.
   - Combining Claim 1 with the Lipschitz increments of $A_n$ also gives nothing, because $1-e^{-2t}$ is concave.

   No sharpening of $\Delta$ was obtained.

## Primary-source log (versions actually read)

- **Yavas–Kostina–Effros**, arXiv:2203.01418v3 (22 Aug 2024; IEEE T-IT 70(9):6139–6170, 2024), HTML read in two parts. I used Theorem 5 / (94) for $S(P)$ and $\bar B(P)$, and the statement, in the discussion of Theorem 5, that Shannon's cone converse is "the tightest known converse bound under the equal-power constraint." The text of §VI-C itself was not reachable in my fetches; $U$ was checked numerically instead.
- **Hoehner–Kur**, arXiv:2501.10607v4 (6 Aug 2026; the attempt cites v3). Read: Theorem 1 (antipodal, $\ln N=o(\sqrt d)$, limit $1-e^{-1}$), Lemma 1 (Šidák), the limitations statement, and the Erdős–Few–Rogers remark. The paper has no bound for non-antipodal or exponential-$N$ arrangements.
- **Zlatanov**, arXiv:2607.14768v2 (21 Jul 2026), abstract: a high-SNR regime with blocklength fixed, so no overlap.
- **Random-covering CLT**, arXiv:2604.07711, abstract: random caps only.
- **Erseghe**, arXiv:1511.04629v2, abstract only: Laplace-integral approximations of the PPV bounds, with no claim beyond the cone bound.
- **Moulin**, arXiv:1311.0181 (v3, Dec 2016): known only from the abstract and search summary. It covers DMCs, and for AWGN only the third-order order of magnitude. I did not read the full text.
- **Not re-read:** Polyanskiy–Poor–Verdú 2010, Tan–Tomamichel 2015, Shannon 1959, and Šidák 1967. Their cited content is standard: the third-order $\tfrac12\ln n$, the cone bound, and the slab inequality.

**Novelty search.** I searched for improvements of Shannon's cone bound at the constant level, and for deterministic partial-covering bounds for spherical caps at fixed angle or exponential $N$. Neither search turned up a prior instance. Priority is plausible but not certain.

## Scores (IEEE T-IT axes, for a manuscript built on these results)

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | Capped while Lean is pending. Equal-power proofs check line by line; the maximal-power part is conditional. |
| Novelty | 4/5 | First deterministic cap-covering bound in the exponential regime known to me, and first constant-level improvement of the cone converse. |
| Significance | 3/5 | Only $0.076$ bits, 9% of the gap. Conceptually notable: it beats the tightest known equal-power converse, and the calibration identity reduces the remaining question to a covering problem. |
| Exposition | 3/5 | Dense. Ingredient (3) and the $j_n$ expansion are cited rather than proved. |

## Strongest case for rejection

1. The gain is $0.053$ nats, a fixed universal constant that is negligible at practical blocklengths. The covering mechanism converges at rate $n^{-1/4}$, so the result says nothing about $n$ in the hundreds.
2. The cone expansion and the local density limit (3) are imported from YKE and from an unrefereed attempt; they are checked here only numerically.
3. The maximal-power statements rest on an unrefereed transfer theorem.
4. The factor-2 loss is an artefact of Šidák's inequality. A referee could reasonably ask the authors either to close it, which would solve the problem, or to show it is necessary.

## Recommendation

**Draft as Note.** A manuscript may include:
- (i) Claim 1 as a theorem on partial coverings, with the Šidák-perturbation proof.
- (ii) Identity (4) as a lemma.
- (iii) Claim 2 for **equal-power** codes under average and maximal error, with $\Delta=-\ln t_0-2E_1(2t_0)\in(0.05290,0.05291)$ and a numerically certified enclosure. The full proofs of (3) and of the $j_n$ expansion must be written out or precisely cited.
- (iv) The calibration identity $\Delta_{e^{-t}}=\gamma$.
- (v) Item 2 of the Sharpening section as a labelled conjecture/remark only.

The maximal-power extension may appear only as a remark that is explicitly conditional on the ball-to-sphere transfer, unless that transfer passes its own independent referee.
