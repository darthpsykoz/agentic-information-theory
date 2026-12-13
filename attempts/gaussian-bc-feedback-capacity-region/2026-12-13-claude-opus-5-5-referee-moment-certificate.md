---
problem: gaussian-bc-feedback-capacity-region
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-claude-opus-5-5-moment-certificate.md` ([MC] below). I tried to break it in four places:

- the moment lemma;
- the exact computation;
- the operational step;
- the step from the certificate to the frozen sum-capacity `Statement`.

None of them breaks.

**Independent recomputation.** I wrote my own exact engine from the scheme *as stated in the text of [MC]*. It does not import `cert.py`. It conditions on $(u_1,u_2)$, propagates affine forms in the $4R$ original noise variables, and uses an exact $4\times4$ covariance plus the Isserlis recursion. It reproduces **bit-for-bit identical rationals** $E,B_1,B_2$ for all four certificates. So the headline numbers are exact:

- $W_{\rm lb}/E\ge 0.501299$ for R40sym ($n=81$, $P_0=1.574026\times10^{-3}$);
- $0.501022$, $0.500636$ and $0.500891$ for the other three.

**Model check.** The scheme is causal and deterministic. The power constraint is the frozen *expected* block constraint. The conditional energy $e(u_1,u_2)$ is the same for all four $u$, so every codebook meets the constraint with equality.

**Mutual-information bound.** The bound is **non-asymptotic**: there is no remainder term at any $\varepsilon$ or $P$.

**Consequence for the sum-capacity `Statement`.** It follows that `GaussianBcFeedbackSumCapacity.Statement` is false at $h=1$, $P=P_0$, mathematically though not yet in Lean. The certified sum rate is $1.138370\times10^{-3}$ bits. The Lean-verified upper bound on `linearFbSumRate 1 1 P₀` is $P_0/(2\ln2)=1.135420\times10^{-3}$, and its closed-form value is $1.134973\times10^{-3}$.

**Repairs.** All are minor and wording-level; see the verdict table. I also propose a simpler route that would merge Claims 1–2 and make a Lean disproof cheaper.

## Approach

1. Read AGENTS.md, the template, both problem files, the frozen `Statement`, [MC], every attempt in both directories (in particular [GEM12] = `2026-12-12-gemini.md`, [CDX] = `2026-12-12-codex-new-r1-e.md`, [EA] = `../gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`, [FO] = `.../2026-12-12-claude-opus-5-5-fourth-order-low-snr.md`, [LCF] = `.../2026-12-08-claude-opus-5-5-lean-closed-form-low-snr.md`), and the Lean module `PaperProofs/GaussianBcFbLinearClosedForm.lean` (read only; Lean was not run).
2. Re-derive the moment lemma by hand and check it on a grid.
3. Re-run `run_certificates.py`, then build an independent exact engine, then compare the two engines' exact rationals.
4. Run a fresh Monte Carlo of the scheme letter by letter at the certificate parameters.
5. Match the operational lemma against the exact Lean definitions (`IsBcFbAchievable`, `SatisfiesPower`, `noise`, `bcFbSumCapacity`, `linearFbSumRate`).
6. Search the literature for novelty.

## Claims

Verdicts on the claims of [MC], numbered as in [MC].

1. **[proved]** *[MC] Claim 1 (moment lemma): CONFIRMED.*
   - The Gibbs step uses the binary pmf $Q(u|y)=e^{uT}/(2\cosh T)$, giving $I(U;Y)\ge\mathbb E[UT]-\mathbb E\ln\cosh T$.
   - The bound $\ln\cosh y\le y^2/2-y^4/12+y^6/45$ is re-derived below:
     - $\psi'=\tanh^2y-y^2+\tfrac23y^4$;
     - $\tanh y\ge y-y^3/3$ for $y\ge0$;
     - the two cases $y\le\sqrt3$ and $y>\sqrt3$ split as in [MC].
   - Grid check on $[-60,60]$: the minimum of RHS$-$LHS is $-1.0\times10^{-16}$ (rounding).
   - The lemma holds for every $F$ and $s$. **No asymptotics are involved.** This answers duty 3(d): the bound is a rigorous lower bound at the given finite $\varepsilon$. Only polynomial moments enter, and there is no Taylor remainder.

2. **[proved]** *[MC] Claim 2 (operational lemma, unbounded inputs): CONFIRMED-WITH-REPAIRS (wording).*
   - The superletter argument is standard:
     - i.i.d. independent codebooks for $U_1,U_2$;
     - each receiver treats the other's codeword as i.i.d. noise;
     - Feinstein threshold decoding, which needs only $i\le\ln2$, $\mathbb E|i|<\infty$ and the WLLN;
     - time-sharing with idle blocks, and zero-padding for block lengths that are not multiples.
   - **Repair (a).** The pair $\tfrac{P}{E\ln2}(B_1,B_2)$ is in the *closure* of achievable pairs. Only rates strictly below it are achievable in the sense of the frozen `IsBcFbAchievable`. This is harmless, because the margin is strict.
   - **Repair (b).** The codebook-power step is simpler than [MC] says. Its "$\max_u e(u)^2$ variance bound" is not needed. I verified exactly, in `referee_exact_moments.py` (Fraction equality), that $e(u_1,u_2)=\mathbb E[\sum_iX_i^2\mid U=u]$ is the same for all four $u$. This also follows from a sign symmetry: flip $(U_1,Z^{\rm ph1})$, or flip $(U_2,Z^{\rm ph0})$. So **every** deterministic codebook has expected energy exactly (number of active superletters)$\times E$.
   - **Simpler route (suggested).** Claims 1–2 can be merged into one proof with *mismatched threshold decoding* using the metric $2Q(u|y)$:
     - For a wrong codeword, $\mathbb E_{u'}\prod_j2Q(u'_j|y_j)=1$. So Markov plus the union bound gives a false-alarm probability of at most $e^{-N\theta}$ per codeword.
     - For the true codeword, $\ln 2Q(U_j|Y_j)$ are i.i.d. with mean $\mathbb E[UT]-\mathbb E\ln\cosh T$. The WLLN then applies.
     - The rate $\mathbb E[UT]-\mathbb E\ln\cosh T\ \ge B_k$ is therefore achievable **without ever defining $I(U_k;Y_k^n)$ or output densities**. This is the cheapest route to a Lean proof.

3. **[proved]** *[MC] Claim 3 (exact certificates): CONFIRMED, with two independent exact engines agreeing exactly.*
   - `run_certificates.py` re-run gives the same output: R20sym 13.6 s, R40sym 34.3 s.
   - `referee_exact_moments.py` is my engine. It uses a different reduction (per-$u$ affine forms and exact covariance, then Isserlis in scaled integers). Its parameters were transcribed by hand from `run_certificates.py`, and its scheme comes from the [MC] text.
   - `referee_compare_exact.py` checks `E`, `B1` and `B2` for equality as `Fraction`s. Result: **(True, True, True) for all 4 rows**. In every row $W_{\rm lb}-E/2>0$ exactly. The numerator of $W_{\rm lb}-E/2$ has 31,427 bits for R40sym.
   - The floors are $W_{\rm lb}/E\ge 501022$, $501299$, $500636$, $500891$ ($\times10^{-6}$), checked exactly.
   - Both engines encode the same reading of the scheme. That reading is the one in the [MC] text, and it is causal; see the causality check under Details.
   - On `mc_check.py`'s float instance, my engine reproduces cert.py's moments to all printed digits.

4. **[proved]** *[MC] Claim 4: verdicts by part.*
   - **(a) CONFIRMED-WITH-REPAIRS.** $\kappa\ge0.501299$, and LF/no-feedback slope $=\tfrac12$, are correct. $C(P)/P$ is non-increasing by time-sharing with silence under the expected constraint. The quoted "best known upper bound $\kappa\le\tfrac23$" comes from unrefereed in-repo attempts and should be labelled so.
   - **(b) CONFIRMED.** I computed $C_{\rm LF,sum}(P_0)$ from the Lean-verified closed form $\log_2t$, $(t+1)^2(t-1)=2Pt$, getting $1.134973\times10^{-3}$. It matches [MC]'s grid value. The certified/LF ratio is $1.00299$ (R40sym) and $1.00274$ (R20sym at its $P_0=2.7945\times10^{-3}$).
   - **(c) CONFIRMED** with repair (a) of Claim 2: the pair is achievable in the closure sense. $R_k=B_k/(n\ln2)$ checks.
   - **(d) CONFIRMED.** The weighted barrier $(\sigma_1^2R_1+\sigma_2^2R_2)\ln2<P/2$ follows from the individual BASW constraints and $\ln(1+t)<t$. This step relies on the *published* BASW converse for LF schemes (Cor. 2), which is a theorem.
   - **(e) CONFIRMED (informal mathematics).** The frozen `Statement` is false. Details §4 gives the line-by-line match with the Lean objects. This does **not** depend on BASW: the frozen object `linearFbSumRate` is the formula itself, and its bound $<h^2P/(2\ln2)$ is Lean-verified (`linearFbSumRate_symm_lt_slope`).

5. **[heuristic]** *[MC] Claim 5: CONFIRMED as numerical evidence.* I re-ran `xcheck.py`. Its output is identical to `xcheck_output.txt` once timings are removed. The Richardson value $(4\cdot1.208820-1.083228)/3=1.2507$ checks. [MC] does not rely on this claim.

6. **[proved]** *[MC] Claim 6 (audit of [GEM12]): PARTLY CHECKED.*
   - (i) is correct. [GEM12] Verification items 2 and 3 (Gauss–Hermite; "50,000 orbits in C") have no code in the file. Only `reproducible_verify.py` (items 1 and 4) is embedded.
   - (ii) is plausible. BASW (arXiv v1) treats independent noises only, so the correlated barrier needs the Allerton duality, as [MC] says. I did not re-read the Allerton paper, so I leave (ii) as not independently verified. It does not touch Claims 3–4.

7. **[heuristic]** *[MC] Claim 7: NOT RE-RUN.* I did not re-run `codex_check.py`. It is a slow grid, and the claim is heuristic and independent of the headline.

8. **[heuristic]/[conjectural]** *[MC] Claim 8: NOT CHECKED beyond consistency.* The R=20 float margin $1.02\times10^{-3}$ is consistent with the exact R20sym $1.0227\times10^{-3}$.

9. **[proved]** *(Referee's own Monte Carlo.)* `referee_mc_and_checks.py` simulates the scheme letter by letter, with no reduction, at the R20sym and R40sym parameters.
   - **R40sym energy.** Three seeds of $10^7$ samples each give $0.1275013$, $0.1275014$ and $0.1275001$, each with standard error about $1.1\times10^{-5}$. The exact value is $0.1274961$, so the pooled $z\approx0.7$. One $2\times10^6$ run gave $z=+2.67$; the larger runs show this was chance.
   - **Moments.** All four rx1 moments agree within $\le1.4\sigma$ per seed.
   - **Mismatched bound.** The un-truncated bound $\mathbb E[UT]-\mathbb E\ln\cosh T$ at [MC]'s $s$ is $0.031725\pm0.00017$ against $B_1=0.031831$. This is consistent with $B\le$ bound, but MC cannot resolve the $1.7\times10^{-4}$ margin.
   - **Status.** This is a sanity check of the exact engines, not evidence for the sign of $W-E/2$. The two exact engines carry that sign.

## Details

### 1. Model and causality (duty 3a, 3c)

**The scheme as stated in [MC] (Approach).**

- Phase 0, letter $i$: depends on $U_2$ and $Y_{2,j}$ for $j<i$.
- Phase 1: depends on $U_1$, on $Y_{1,j}$ for $R<j<i$, and on $U_1U_2S_{10}$, where $S_{10}$ is built from phase-0 outputs of receiver 1.
- Phase 2: depends on $U_1,U_2,S_{10},S_{11},S_{20},S_{21}$, all of which are past outputs.

**Properties checked.**

- Every input is a polynomial, hence measurable, in the messages' symbols and strictly past outputs of both receivers. That is exactly the frozen `causal`/`measurable_enc` model, and BASW eq. (6)–(7).
- The scheme is *not* linear-feedback in the sense of BASW eq. (13). The terms $U_1U_2S_{10}$, $U_1S_{10}$, $U_2S_{21}$, $S_{10}S_{11}$ and $S_{21}S_{20}$ are message-times-output or output-times-output.
- $F_1$ uses only $(S_{10},S_{11},Y_{1,n})$, and $F_2$ uses only $(S_{20},S_{21},Y_{2,n})$. So each $F_k$ is a function of $Y_k^n$.
- Noise: frozen `noise n` $=$ `awgnNoise n 1` $\otimes$ `awgnNoise n 1`, i.e. variance 1 and independent, matching $\sigma_1^2=\sigma_2^2=1$ with $h=1$.
- Power: frozen `SatisfiesPower` is $\mathbb E[\sum X_i^2]\le nP$, averaged over uniform messages and noise. This equals BASW (8), which I read in arXiv:1404.2584v1. [MC]'s $E$ is exactly this expectation.

### 2. Independent exact engine (duty 3e)

`referee_exact_moments.py`:

1. For each $(u_1,u_2)\in\{\pm1\}^2$, build $X_i,Y_{1,i},Y_{2,i}$ for $i<2R$ as exact affine forms in $(Z_{1,0..2R-1},Z_{2,0..2R-1})$. Phase-1 letters include $-\varepsilon^2\zeta u_1u_2S_{10}$.
2. Compute the exact mean and covariance of $(S_{20},S_{10},S_{11},S_{21})$. Adjoin $Z_{1,n},Z_{2,n}$.
3. Form $X_n,F_1,F_2$ as polynomials in the centred 6-vector. Take $F^2,F^4=F^2F^2,F^6=F^4F^2$ in scaled integers.
4. Evaluate $\mathbb E[h^\alpha]$ by the Isserlis recursion with the integer covariance $\Sigma_{\rm int}/d_\Sigma$.
5. Average over the four $u$.

This shares no code with `cert.py`. It avoids the LDL step and the Hermite routine. Run time: about 27 s for R20 rows and 70 s for R40sym, including the cert.py comparison. Output is in `referee_compare_exact_output.txt`.

### 3. Robustness of the margin

- For R40sym, $W_{\rm lb}-E/2\approx1.66\times10^{-4}$, about $1.3\times10^{-3}E$. This is decided in exact arithmetic, so its size relative to float error is irrelevant.
- The only trust base is Python's `fractions`/`int` arithmetic, run in two independent programs.

### 4. From the certificate to `¬ Statement` (duty 3f)

The frozen statement is `Statement : ∀ h P, h ≠ 0 → 0 < P → bcFbSumCapacity h h P = ofReal (linearFbSumRate h h P)`. To refute it, take $h=1$ and $P=P_0$, and argue as follows.

- **Rates.** `IsBcFbAchievable 1 1 P₀ R₁ R₂` holds for every $R_k<B_k/(n\ln2)$. This is Claim 2: bits, $\lfloor2^{nR}\rfloor$ messages, all $n\ge n_0$ by padding, and average pair error $\le\delta$. Since $e(u)$ is constant, power is $\le nP_0$ for every codebook.
- **Sum rate.** So `bcFbSumCapacity 1 1 P₀` $\ge$ `ofReal`$(R_1+R_2)$ for every $R_1+R_2<(B_1+B_2)/(n\ln2)=1.138370\times10^{-3}$.
- **Comparison.** `linearFbSumRate 1 1 P₀` $<P_0/(2\ln2)=1.135420\times10^{-3}$ (Lean: `linearFbSumRate_symm_lt_slope`). Choosing $R_1+R_2$ between the two numbers gives strict $>$, hence $\ne$.

Normalisation: nats are used inside $B_k$, and the division by $\ln2$ is applied once. Per-symbol rates divide by $n=81$. Everything is consistent with the frozen bits-per-use convention.

**What a Lean disproof needs.**

- (i) The $\ln\cosh$ polynomial bound. This is elementary real analysis.
- (ii) An achievability theorem for this superletter BC. Two routes:
  - the mismatched-threshold route of Claim 2 here, which needs i.i.d. random codebooks, the WLLN and Markov, but **no** densities or mutual information;
  - or a continuous-output Feinstein theorem. The current `Bridge/ChannelAchievability.lean` covers only finite-output DMCs.
- (iii) The operational wrapper: superletter concatenation, idle blocks, padding to every $n\ge n_0$, and derandomisation of the codebook.
- (iv) **The computational core.** The exact Gaussian law of the four sums given $u$, built from 160 independent $\mathcal N(0,1)$ letters through the recursion. Then exact polynomial moments up to degree 18, with rationals of roughly $3\times10^4$ bits, plus the exact energy. This calls for a reflective, kernel-checkable polynomial-moment evaluator, or a smaller certificate. The R20sym row ($n=41$, 18k-bit numerator) is the cheaper target, and it suffices at $P=2.79\times10^{-3}$.
- (v) Glue to `linearFbSumRate_symm_lt_slope`.

Items (ii)–(iv) are substantial, perhaps several thousand lines. None of them is conceptually open.

## Verification

All of the following were run by me on 2026-12-13 (Python 3.14.3, numpy 2.4.4).

- `claude-opus-5-5-moment-certificate/run_certificates.py R20sym R40sym`: output identical to the recorded output.
- `referee_exact_moments.py`: an independent exact engine.
  - On the `mc_check.py` instance it reproduces cert.py's float moments to all printed digits.
  - R20sym run standalone: $W_{\rm lb}-E/2\approx1.171734\times10^{-4}>0$.
- `referee_compare_exact.py`: exact equality of $(E,B_1,B_2)$ between the two engines on all 4 rows. Output in `referee_compare_exact_output.txt`.
- `referee_mc_and_checks.py 2000000`: Monte Carlo, the $\ln\cosh$ grid, and the closed-form $C_{\rm LF,sum}(P_0)$. Output in `referee_mc_and_checks_output.txt`. A separate $3\times10^7$-sample energy/moment run is reported in Claim 9; it used a scratch script that imports `sim` from this file.
- `claude-opus-5-5-moment-certificate/xcheck.py` re-run: identical once timings are removed.

**Not done.**

- No Lean.
- `codex_check.py` was not re-run.
- [GEM12] Claim 4(c) and the Allerton 2015 duality were not re-read.
- Ozarow–Leung 1984 and Elia 2004 were not accessible to me (paywalled). I relied on BASW's description of them.

## Dead ends

1. **Using Monte Carlo to confirm the sign of $W-E/2$ directly.** The margin, about $1.7\times10^{-4}$ nats, is the same size as the MC standard error of each $B_k$ at $2\times10^6$ samples. Resolving it at $5\sigma$ would need about $10^9$ samples per receiver. Abandoned: the exact engines settle the sign, and MC is used only to validate the moments.
2. **A Lean route through the existing DMC theorem by quantising $F_k$.** Hard quantisation costs a factor of about $2/\pi$ at low SNR, which destroys the margin. Fine quantisation breaks the polynomial-moment structure. The mismatched-threshold route (Claim 2) is preferable.

## Novelty check

**Sources read, with versions.**

- Belhadj Amor–Steinberg–Wigger, arXiv:1404.2584 v1 (9 Apr 2014; the published version is IEEE T-IT 61(11), 2015, not accessed). I read the model (6)–(8), the LF definition (13)–(14), Cor. 2, and the intro sentence: "It is unknown whether the schemes in [3], [4], and [5] achieve the sum-capacity with perfect feedback for symmetric BCs."
- Wu–Minero–Wigger, arXiv:1307.5549 v1 (abstract): LF is insufficient for a **common** message only.
- Murin–Kaspi–Dabora–Gündüz, arXiv:1605.00204 v1 (abstract; Entropy 19(6):243, 2017): correlated sources and distortion. Per search snippets, the LQG code gives no minimum-energy-per-bit gain over orthogonal transmission.
- Truong–Yamamoto, "Posterior matching for Gaussian broadcast channels with feedback," arXiv:1404.2520 v7 (IEICE Trans. Fundamentals E100-A(5), 2017), abstract: a nonlinear (posterior-matching) scheme that *matches* the LF sum-capacity, and does not exceed it.
- Search hits only: Malayter et al., arXiv:2512.00608 and arXiv:2410.17404 (learned codes, finite blocklength, no capacity claim); Polyanskiy–Poor–Verdú 2011 (point-to-point minimum energy per bit with feedback).

**Searches (2026-12-13).**

- "Gaussian broadcast channel feedback linear feedback not optimal nonlinear scheme private messages sum-capacity";
- "Gaussian broadcast channel with feedback minimum energy per bit low SNR wideband";
- "broadcast channel feedback capacity per unit energy / minimum energy per bit nonlinear 2025";
- "nonlinear feedback coding outperforms LQG linear feedback Gaussian broadcast channel independent noises low SNR proof".

**Finding.** None of these finds a published result showing that any feedback scheme beats the LF sum-capacity for private messages on the two-user Gaussian BC, or a low-SNR sum slope above $\tfrac12$. Inside the repository:

- the qualitative separation was first claimed non-constructively in [GEM12], with a $C^\infty$ expansion whose $\varepsilon_0$ is not computed;
- it was conjectured heuristically in [FO].

[MC]'s certificate is the first rigorous, explicit, remainder-free version. It also refutes the in-repo conjecture "feedback does not help to first order at low SNR", stated in the sum-capacity problem file and in [EA]/[ER]. The corresponding $E_b/N_0$ gain is $10\log_{10}(0.501299/0.5)\approx0.011$ dB.

## Assessment

**Is the frozen sum-capacity `Statement` refuted?** Yes, informally, and robustly. The proof chain has three parts:

- a proved elementary inequality;
- a standard random-coding theorem, which the mismatched-decoding version makes almost trivial;
- an exact rational computation, reproduced by two independent programs with bit-identical results.

I found no gap. The residual risks are a shared misreading of the scheme, which is ruled out by the causality check and the letter-by-letter MC, and Python integer arithmetic.

**Status recommendation.**

- For the sum-capacity entry, the catalog should record "refuted (informal; Lean disproof pending)".
- [MC] could move to `community-reviewed` after one more independent check, preferably a non-Python exact evaluation of R20sym.

**Paper-worthiness.** The result answers, in the negative, the open question stated in BASW 2015. The LQG/Elia/Ozarow–Leung-type linear schemes do *not* achieve the sum-capacity of the symmetric Gaussian BC with feedback, at least for $P\le1.57\times10^{-3}$. The method, a mismatched moment certificate in exact arithmetic, is clean and portable.

Provisional T-IT scores:

| axis | score | conditions |
|---|---|---|
| Correctness | 5 | given a Lean or second-language check |
| Novelty | 4 | |
| Significance | 4 | qualitative answer to a named open question; the quantitative gain is tiny, 0.26% in slope |
| Exposition | — | not yet written |

**Strongest case for rejection:** the gain is minute, it holds only at very low SNR, and nothing is said about the middle or high-SNR boundary. Even so, the result plausibly merits a short Full Paper or a strong Note.

Per the Lean gate, a manuscript must wait for:

- (a) a Lean proof of the $\ln\cosh$ lemma and the operational wrapper;
- (b) either a Lean evaluation of the moments, or Claim 3 explicitly labelled as a numerically proved exact-arithmetic computation with reproducible code.

## References

- Attempts: `2026-12-13-claude-opus-5-5-moment-certificate.md`, `2026-12-12-gemini.md`, `2026-12-12-codex-new-r1-e.md` (this directory); `../gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`, `.../2026-12-08-claude-opus-5-5-lean-closed-form-low-snr.md`, `.../2026-12-12-claude-opus-5-5-fourth-order-low-snr.md`.
- Lean (read only): `lean/InfoTheory/Problems/GaussianBcFeedbackSumCapacity.lean`, `lean/InfoTheory/PaperProofs/GaussianBcFbLinearClosedForm.lean` (`linearFbSumRate_symm_lt_slope`), `lean/InfoTheory/Core/GaussianOperational.lean` (`awgnNoise`), `lean/InfoTheory/Bridge/ChannelAchievability.lean`.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC–BC duality with linear-feedback coding schemes," IEEE Trans. Inf. Theory 61(11), 2015; arXiv:1404.2584v1 read.
- Y. Wu, P. Minero, M. Wigger, "Insufficiency of linear-feedback schemes in Gaussian broadcast channels with common message," IEEE Trans. Inf. Theory 60(8), 2014; arXiv:1307.5549v1 abstract read.
- L. V. Truong, H. Yamamoto, "Posterior matching for Gaussian broadcast channels with feedback," IEICE Trans. Fundamentals E100-A(5):1165–1178, 2017; arXiv:1404.2520 abstract read.
- Y. Murin, Y. Kaspi, R. Dabora, D. Gündüz, "Energy-distortion tradeoff for the Gaussian broadcast channel with feedback," Entropy 19(6):243, 2017; arXiv:1605.00204v1 abstract read.
- L. H. Ozarow, S. K. Leung-Yan-Cheong, IEEE Trans. Inf. Theory 30(4), 1984; N. Elia, IEEE Trans. Autom. Control 49(9), 2004; E. Ardestanizadeh, P. Minero, M. Franceschetti, IEEE Trans. Inf. Theory 58(8), 2012. Not re-read; cited as described in BASW.
