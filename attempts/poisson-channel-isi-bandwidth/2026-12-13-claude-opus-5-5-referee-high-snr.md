---
problem: poisson-channel-isi-bandwidth
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-claude-opus-5-5-high-snr-constant.md` (the "target").

The target's headline is that for the two-tap Poisson ISI channel, $C=\tfrac12\log A+\log(\max(p_0,p_1)\rho)-\tfrac12\log(2\pi e)+o(1)$, for every $\lambda_0\ge0$. I checked the converse (Claim 5) line by line and found no error. I also checked the lower bound (Claim 4), the time reversal (Claim 1), the Perron data (Claim 3) and the strict ISI penalty (Claim 6). All hold, apart from cosmetic repairs to the scope and citations of Claim 3.

The $p_1=0$ case reproduces the published Lapidoth–Moser constant exactly: eq. (20) of the 2009 journal paper, which I read from the authors' copy.

I re-certified the Perron roots with an independent outward-rounded implementation. At $N=800$ it reproduces the target's enclosures digit for digit. At $N=8000$ it gives nested enclosures about 10× tighter: the loss at $p_0=p_1=1$ is $D_1\in[0.541191,0.541341]$ nats.

There is one substantive caveat, which is quantitative rather than a gap. The converse's $o(1)$ decays only like $A^{-1/16}$. Numerically, the normalizer at $A=10^6$ still exceeds its limit by a factor of about 3, so the converse is non-effective at any practical peak.

I found no prior high-SNR constant for any Poisson channel with ISI. Verdict: the main theorem is **CONFIRMED (single independent referee pass)**. It is a credible core for a manuscript, subject to the Lean gate.

## Approach

1. I read AGENTS.md, the template, the problem file, the prior attempt `2026-12-12-codex-new-r1-d.md`, the target, and all four of its scripts.
2. I fetched primary sources by legitimate routes: author copies and arXiv. Versions are listed under References.
3. I re-derived every inequality of Claims 1–6 by hand. Particular attention went to the points the brief flagged:
   - compactness of the singular kernel;
   - uniformity of the square-root estimate;
   - the direction of the Markov genie bound;
   - validity of the sequential duality bound with memory;
   - the telescoping;
   - the block-resynchronisation overhead;
   - the rounding direction and the rigour of the infinite-dimensional enclosure.
4. I wrote two scripts of my own, prefixed `referee_`, and re-ran the target's three float scripts.

## Claims

1. **[proved]** (rigorous, outward-rounded floating-point evaluation; numerically proved) The table of certified enclosures below, from `code/referee_rho_enclosure.py`. This is an independent implementation that shares no code with `rho_cert.py`.
   - The method is Collatz–Wielandt with a step test function. Each cell integral is evaluated in the cancellation-free form $2(b-a)/(\sqrt{b+c}+\sqrt{a+c})$, every IEEE operation is widened outward by `nextafter`, and sums carry a $\gamma_N$ bound.
   - At $N=800$, grade 3, the output equals the target's Claim 7 table to all printed digits.
   - At $N=8000$, grade 3, with $p_0=1$:

   | $p_1$ | $\rho$ | $\kappa$ | $D_1=\log(2/\rho)$ |
   |---|---|---|---|
   | 0.1 | [1.686212, 1.686314] | [−0.896454, −0.896393] | [0.170602, 0.170663] |
   | 0.25 | [1.520499, 1.520636] | [−0.999900, −0.999810] | [0.274019, 0.274109] |
   | 0.5 | [1.356110, 1.356268] | [−1.114318, −1.114202] | [0.388410, 0.388527] |
   | 0.75 | [1.246290, 1.246459] | [−1.198767, −1.198632] | [0.472841, 0.472976] |
   | 1 | [1.163934, 1.164109] | [−1.267133, −1.266982] | [0.541191, 0.541341] |

   Every interval is nested inside the target's. The target's $D_1(1,1)\in[0.5405,0.5421]$ is therefore confirmed and sharpened to $[0.54119,0.54135]$.
2. **[proved]** The enclosures bound the spectral radius of the **infinite-dimensional** operator, not of a discretisation. The argument (Details §7) needs only:
   - a positive integrable left eigenfunction $\varphi$;
   - $f>0$ a step function;
   - monotonicity of $Kf$ in $x$.

   The mesh and the test vector may be arbitrary floats.
3. **[proved]** At $p_1=0$ the target's formula equals Lapidoth–Moser (2009), eq. (20): $\lim[C-\frac12\log A]=-\frac12\log\frac{\pi e}2$ for $\alpha\ge\frac13$, with any dark current.

   Moreover, the target's *heuristic* Claim 11 (tilted kernel under an average constraint), specialised to $p_1=0$, reproduces LM eq. (17) for $0<\alpha<\frac13$ exactly. The tilt $\nu$ equals LM's $\mu$ from their eq. (14). This is a non-trivial consistency check of Claim 11; Details §3 has the computation.
4. **[heuristic]** (floating point) The converse's $o(1)$ is extremely slow. With the target's own parameters ($\delta=A^{-1/8}$), the normalizer satisfies:
   - $\sup_sZ(s)/(p_0\rho\sqrt A)=5.39,\ 4.47,\ 3.74,\ 3.23$ at $A=10^3,10^4,10^5,10^6$, for $(1,1)$ and $\lambda_0=1$;
   - the central part is already within $10^{-5}$ of 1;
   - the excess is almost entirely the lower window margin, which is $O(\sqrt\delta)=O(A^{-1/16})$ in the worst case.

   This agrees with the lemma's proof and does not contradict it. It does mean the upper bound is vacuous at practical $A$.
5. **Per-claim verdicts on the target:**

   | Target claim | Verdict |
   |---|---|
   | 1 (time reversal) | CONFIRMED |
   | 2 (Markov genie) | CONFIRMED (standard) |
   | 3 (Perron data) | CONFIRMED-WITH-REPAIRS (cosmetic; see Details §2) |
   | 4 (firm lower bound) | CONFIRMED |
   | 5 (main theorem) | CONFIRMED |
   | 6 (strict penalty, monotonicity) | CONFIRMED |
   | 7 (certified $\rho$) | CONFIRMED (reproduced and tightened) |
   | 8 (finite-$A$ genie values) | reproduced; label `[heuristic]` appropriate |
   | 9 (i.i.d. vs Markov constant) | reproduced (0.00788 / 0.00880 / 0.00915 nats); label appropriate |
   | 10 ($L$ taps) | label `[conjectural]` appropriate |
   | 11 (average constraint) | label `[heuristic]` appropriate; consistent with LM at $p_1=0$ (Claim 3 above) |

## Details

### 1. Model and the role of the peak constraint

The target's model agrees with the problem file: $Y_t\sim\mathrm{Pois}(\lambda_0+p_0X_t+p_1X_{t-1})$, $X_0=0$, $X_t\in[0,A]$.

The peak constraint enters in three places:
- it makes $U_t=X_t/A$ live on the compact $[0,1]$, where the transfer operator is defined;
- it bounds $\mu_t$, which matters for $B_A=O(\log A)$ and for the Chebyshev window estimate;
- it makes the clip-to-$[0,1]$ step of the estimator a contraction toward $U_t$.

The target works with $\liminf$/$\limsup$ of $\frac1n\sup I$, so existence of the limit $C$ for fixed $A$ is not needed. Both are shown to have the same $\frac12\log A+\kappa+o(1)$ expansion.

### 2. Claim 3 (Perron data): checked, with cosmetic repairs

- **Compactness.** For $p_0,p_1>0$:
  - $\iint(p_0y+p_1x)^{-1}\,dx\,dy<\infty$, because a $1/r$ singularity at a corner is integrable in 2D. So $K$ is Hilbert–Schmidt and compact on $L^2$.
  - $K\ge(p_0+p_1)^{-1/2}=:c>0$ gives $r(K)\ge c>0$, by monotonicity of the spectral radius of positive operators.
  - Krein–Rutman, or Schaefer, *Banach Lattices and Positive Operators*, Ch. V §6 (irreducible compact positive operators), then gives a positive eigenfunction for $K$ and for $K^\top$.

  *Repair (cosmetic):* the classical Jentzsch theorem assumes a continuous kernel, and this kernel is unbounded at $(0,0)$. Cite Krein–Rutman or de Pagter/Schaefer instead. Simplicity of $\rho$ is never used.
- **Degenerate taps.** When $p_1=0$, $K f=\langle(p_0y)^{-1/2},f\rangle$ is **unbounded on $L^2$**, since $y^{-1/2}\notin L^2$. When $p_0=0$, $\psi\propto x^{-1/2}$ is unbounded. So the sentence "ρ is an eigenvalue on $L^2$ … $\psi$ bounded", for "$p_0,p_1\ge0$ not both zero", is false at the endpoints.

  *Repair:* restrict those assertions to $p_0,p_1>0$ and treat the rank-one cases separately. The target already does this for $p_1=0$, and $p_0=0$ goes through Claim 1. No downstream claim is affected: Claim 4 assumes $p_0>0$, and the converse at $p_1=0$ uses $\psi\equiv1$.
- **Bootstrap.** $\psi\lesssim x^{-1/2}\to x^{-1/4}\to$ bounded. This is correct: the AM–GM bound $K\le(4p_0p_1xy)^{-1/4}$ holds, and so do the integrability of $y^{-3/4}$ and the lower bound $\psi\ge c\|\psi\|_1/\rho$. Continuity by dominated convergence also holds. (In fact $\varphi$ is bounded too, by the same bootstrap with $K\le(p_1x)^{-1/2}$, but $\varphi\lesssim y^{-1/2}$ suffices.)
- **Variational formula.** The stationary law $\varphi\psi$ and the telescoping identity are correct. The "≤" direction needs a convention when $\mathbb E\log S=-\infty$, but only the "≥" (attainment) direction is used later. Minor.

### 3. Lapidoth–Moser consistency (my Claim 3)

**Peak only.** At $p_1=0$, $\rho=2/\sqrt{p_0}$, so $\kappa=\frac12\log p_0+\log2-\frac12\log(2\pi e)=\frac12\log p_0-\frac12\log\frac{\pi e}2$. This is LM (2009) eq. (20) with peak $p_0A$.

LM's lower-bound functional, $h(X)-\frac12\mathbb E\log X$ (their eq. (31)), is exactly the $p_1=0$ case of the target's pressure functional. The target should credit this.

**Average constraint.** Take Claim 11 at $p_1=0$: $\rho_\nu=\int_0^1y^{-1/2}e^{-\nu y}dy=\sqrt{\pi/\nu}\,\mathrm{erf}\sqrt\nu$.

- Integrating by parts, $\mathbb E_\nu U=\frac1{2\nu}-\frac{e^{-\nu}}{\nu\rho_\nu}=\frac1{2\nu}-\frac{e^{-\nu}}{\sqrt{\pi\nu}\,\mathrm{erf}\sqrt\nu}$, which is LM's eq. (14) with $\nu=\mu$.
- $\log\rho_\nu$ is convex, so the minimum of $\log\rho_\nu+\nu\alpha$ sits at $\mathbb E_\nu U=\alpha$, i.e. at $\nu=\mu$, with value $\alpha\mu+\log\rho_\mu$.
- From (14), $\frac12-\alpha\mu=\sqrt\mu e^{-\mu}/(\sqrt\pi\,\mathrm{erf}\sqrt\mu)$, so $-(1-\alpha)\mu-\log(\frac12-\alpha\mu)=\alpha\mu+\log\rho_\mu$.

That is exactly LM eq. (17) after adding $-\frac12\log2\pi e$.

### 4. Claim 4 (lower bound): CONFIRMED

- **Genie direction.** $I(X^n;Y^n)=\sum_tI(X_t;Y^n|X^{t-1})\ge\sum_tI(X_t;Y_t|X^{t-1})$. The Markov property and the independence of the noise give $=I(X_t;Y_t|X_{t-1})$. The direction is correct for every Markov input.
- **Change of variables.** The decomposition $h(X_2|X_1)-h(X_2|X_1,Y_2)$ and the change of variables $V=2\sqrt{\lambda_0+p_1x'+p_0X_2}$ (Jacobian $p_0/\sqrt{\mu_2}$) are correct. So is $h(V|X_1,Y_2)=h(V-2\sqrt{Y_2}|X_1,Y_2)\le\frac12\log(2\pi e\,\mathbb E\beta)$.
- **Algebra.** The bound reassembles to the stated one: I re-derived every term.
- **β estimate.** $\beta\le4$ holds via $(\sqrt Y-\sqrt\mu)^2\le(Y-\mu)^2/\mu$, and $\beta\to1$ via the split at $(1-\delta)\mu$ plus Chernoff.
  - The estimate is uniform in the state only in the sense needed: the corrections enter through $\mathbb E_S\beta(\lambda_0+AS)$, and dominated convergence ($\beta\le4$, $S>0$ a.s.) suffices.
  - The dark current enters only via $\mathbb E\log(1+\lambda_0/(AS))\downarrow0$, using $\mathbb E|\log S|<\infty$.
  - Floating-point values: $\beta(10)=1.052$, $\beta(10^3)=1.0004$ (`referee_checks_output.txt`).

### 5. Claim 5 (converse): CONFIRMED

- **Duality bound.** The "sequential duality bound" here is just Gibbs' inequality, $H(Y^n)\le\mathbb E[-\log R(Y^n)]$, for an explicit pmf $R$ on $\mathbb Z_{\ge0}^n$. It needs no memorylessness and no LM-2003 machinery. $R$ is a valid pmf:
  - $r(\cdot|s)$ is a mixture of a normalised window law and $r_2(y)=1/((y+1)(y+2))$;
  - the in-block product is sequential;
  - each block is a uniform mixture over $G+1$ starting grid points;
  - blocks multiply.
- **Pointwise lower bound of the mixture.** Bounding the mixture below by the term $g^*(X)$ is a pointwise inequality, so choosing $g^*$ as a function of $X$ inside the expectation is legitimate.
- **Telescoping.** With $F=-\log r-\log\psi(s)+\log\psi(\sigma)$ and $s_t=\sigma(y_t,s_{t-1})$, the $\psi$ terms telescope exactly within each block, leaving at most $L=\log(\psi_{\max}/\psi_{\min})$ per block.
- **Overhead.** $(n/T+1)(\log(G+1)+L)/n=O(\log A/A^{1/4})+O(\log A/n)$.
- **Estimator error.** $u_{s_{t-1}}(Y_t)=U_t-\frac{p_1}{p_0}e_{t-1}+\frac{N_t}{p_0A}$, and clipping to $[0,1]\ni U_t$ is 1-Lipschitz toward $U_t$. Together with $\mathbb E|N_t|\le\sqrt{\mu_t}$:
  - $\mathbb E|e_t|=O(T\sqrt A/A)=O(A^{-1/4})$;
  - $\Pr[|e|>\delta]=O(A^{-1/8})$.

  This is the only use of $p_1\le p_0$. The case $p_0=p_1$ is covered because the bound is linear in $T$.
- **Window.** If $|e_{t-1}|\le\delta$ and $Y_t\notin W_s$, then $|N_t|>p_0A\delta$. Chebyshev gives $O(A^{-3/4})$. The out-of-window part of $\mathbb E F$ is bounded by Cauchy–Schwarz as $O(\log A\cdot A^{-3/8})$. In-window terms are nonnegative for large $A$, so $\mathbb E[g1_{\rm in}]\le\mathbb Eg$ is legitimate.
- **Normalizer lemma.** The central sum is at most $p_0\sqrt A(K\psi)(s)+o(\sqrt A)$:
  - $(y+1)^{-1/2}\le\int_y^{y+1}v^{-1/2}$;
  - the modulus of continuity of $\psi$;
  - $b\ge p_1As$ (dark current only helps).

  The margins are $O(\sqrt{A\delta})$ and $O(\sqrt A\delta)$. The lemma is correct as stated, $\zeta_A\to0$. Floating-point checks (`referee_checks.py`) confirm the central part tends to 1 (within $10^{-5}$ at $A=10^5$). They also show the margins decaying at the predicted slow rate (my Claim 4).
- **Poisson entropy (a).** I verified the proof:
  - Robbins (exact at $y=0$);
  - convexity of $\phi(t)-\frac{(t-1)^2}2+\frac{(t-1)^3}6$, whose second derivative is $1/t+t-2\ge0$;
  - $\log t\ge(t-1)-2(t-1)^2$ on $t\ge\frac12$;
  - $\mathbb E[(T-1);T\ge\frac12]\ge0$;
  - the Chernoff bound $e^{-\mu/8}$.

  Numerically, $\min_{\mu\in[2,10^5]}[H-(\frac12\log2\pi e\mu-\theta)]=1.08\times10^{-5}>0$.
- **Case analysis.** It is exhaustive (small $\mu$ / large $\mu$ with good estimate / bad estimate). Each case's bound is correct. The bad-estimate case costs $B_A\cdot O(A^{-1/8})=O(A^{-1/8}\log A)$.
- **Why $\log p_0$ is right and not too small.** The bound charges each step $\log Z(s)+\frac12\log\mu_t-H(\mathrm{Pois}\,\mu_t)$. It never needs the true conditional output law, only the window and the $\frac12\log(y+1)$ weight, so the $O(\sqrt A)$ state-estimation error, which is of the same order as the shot noise, costs nothing at $O(1)$. This is the key idea, and it is sound.
- **Case $p_1>p_0$.** Time reversal plus $\rho(p_0,p_1)=\rho(p_1,p_0)$, the transpose kernel. The target correctly explains why a direct converse must fail there.

### 6. Claims 1 and 6: CONFIRMED

**Claim 1.** The index map $j=n+2-t$ sends $Y_t$, $2\le t\le n$, to $\tilde Y_j\sim\mathrm{Pois}(\lambda_0+p_1W_j+p_0W_{j-1})$ exactly. Then $I(X;Y_1|Y_2^n)\le H(Y_1)\le$ the geometric maximum-entropy bound, which is $O(\log A)$ and becomes $O(\log A/n)$ after dividing by $n$. The bijection preserves peak and mean.

**Claim 6.** Both strict inequalities follow by pairing with a.e.-positive eigenfunctions against a kernel that is strictly smaller on $x>0$. For the monotonicity step, use $\varphi$ of the larger $p_1$ and $\psi$ of the smaller. Correct.

The remark that AWGN ISI has no such loss is consistent with the Mahler-measure (Jensen-formula) high-SNR constant, since $\mathsf M(p_0,p_1)=\max(p_0,p_1)$. It is a remark, not a claim.

### 7. Rigour of the certified enclosures (my Claims 1–2)

Let $\varphi>0$ be integrable with $K^\top\varphi=\rho\varphi$. For any step $f>0$, $Kf\le sf$ everywhere implies, by Tonelli, $\rho\langle\varphi,f\rangle=\langle\varphi,Kf\rangle\le s\langle\varphi,f\rangle$, and $0<\langle\varphi,f\rangle<\infty$. The same holds with $\ge$.

$Kf$ is nonincreasing in $x$ because the kernel is decreasing in $x$ and $f\ge0$. So on cell $i$ it lies between its values at the two cell endpoints. Only the evaluation of $Kf$ at mesh points needs enclosing. The mesh points and $f$ are just chosen floats; the true $Kf$ is evaluated for that exact step function on that exact float partition.

The target's code:
- uses mpmath `iv` at 80 bits;
- takes $p_1$ from the decimal string, which is correct;
- takes lower endpoints for the minimum and upper endpoints for the maximum;
- rounds the printed values outward.

I found no rounding-direction error. Mine reproduces it exactly at $N=800$. The enclosure width is first order in the mesh size, because the bound cannot beat the variation of $Kf$ across a cell. Hence about $10^{-4}$ at $N=8000$.

### 8. Assessment for a manuscript (IEEE T-IT bar)

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | No error found in a full line-by-line pass. 5/5 needs a second independent pass and the Lean gate. |
| Novelty | 4/5 | First exact second-order high-SNR constant for any Poisson ISI channel that I could find. Also the qualitative "delayed tap strictly hurts" phenomenon, which has no AWGN analogue. |
| Significance | 3–4/5 | Canonical but narrow: two taps, asymptotic only. The Perron/pressure characterisation and the telescoping duality output law are reusable. |
| Exposition | 3/5 | Terse: the parameter choices and the case analysis need full write-up. |

The work is note-ready now. It becomes Full-Paper material if Claim 10 is proved for minimum-phase $L$-tap filters and Claim 11 (average power) is made rigorous. An effective converse would also help: for instance $\delta\approx A^{-1/4}\log A$, which still dominates the estimator error and would improve the margin rate.

**Strongest case for rejection:**
- The theorem is a pure $o(1)$ statement, and its converse is numerically vacuous below astronomically large $A$.
- The tools are individually standard: variance stabilisation, a power-law output law in a Gibbs/duality bound (as in LM 2009), and Perron transfer operators. The novelty lies in combining them through the telescoping $\psi$ weight.
- The constant is only implicit, as a Perron root.
- Only $L=1$ is settled.

## Verification

- **Commands.** From the repo root:
  - `.venv/bin/python -I attempts/poisson-channel-isi-bandwidth/code/referee_rho_enclosure.py 800 3` reproduces the target table exactly, in under 1 s.
  - `... referee_rho_enclosure.py 8000 3` takes about 30 s; its output is `code/referee_rho_enclosure_N8000_output.txt`.
  - `... referee_checks.py` takes about 4 s; its output is `code/referee_checks_output.txt`.
- **Grade-2 mesh check.** A grade-2 mesh at $N=4000$ gives intervals that overlap the grade-3 ones and are nested in the target's.
- **Target scripts.** I re-ran `markov_lb.py` and `iid_constant.py`. They reproduce the Claim 8 and 9 tables to all printed digits.
- **Status.** This is one fresh-context referee pass by the same model family as the target's author. It is not independent in the human sense. No Lean was run, as required by the brief, and the problem has no frozen statement.

## Dead ends

1. **Searching for a counterexample to the normalizer lemma.** The first numerical run gave $\sup_sZ/(p_0\rho\sqrt A)\approx3$–5. Decomposing it showed that the central part tends to 1 and that the excess is the lower margin, decaying like $\delta^{1/2}$–$\delta$. So this is not a counterexample, only slow convergence (my Claim 4).
2. **Looking for a simple scheme for $(1,1)$ that beats $\frac12\log A+\kappa$.** Using alternate slots gives prelog $\frac14$, and i.i.d. inputs are worse (Claim 9). I found nothing, which is consistent with the converse.

## Novelty check

**Searched (2026-12-13):**
- "capacity Poisson channel intersymbol interference high SNR asymptotic peak constraint";
- "Poisson channel with memory ISI capacity high SNR Markov input molecular communication LTI-Poisson asymptotic";
- ""Poisson" "intersymbol interference" capacity high SNR photon counting asymptotic 2015–2026".

**Checked:**
- Arjmandi et al., arXiv:1410.3988 (low-SNR focus);
- Ahmadypour–Gohari, arXiv:2011.05931 (one-bit transmission over a Poisson channel with memory; abstract, v2 2021);
- Yuan–Peng, arXiv:2607.22234v2 (i.i.d.-input finite support; abstract);
- arXiv:1901.06218 (sample-based receiver);
- arXiv:1401.5767 (Wang–Wornell, low power);
- Cheraghchi–Ribeiro, arXiv:1801.02745 and arXiv:2010.14858 (memoryless).

I found no high-SNR constant, nor any ISI-penalty statement, for Poisson ISI. This agrees with the target's search.

## References

- **Target:** `attempts/poisson-channel-isi-bandwidth/2026-12-13-claude-opus-5-5-high-snr-constant.md` and its `code/` scripts. **Prior attempt:** `2026-12-12-codex-new-r1-d.md`, read for context and not re-refereed.
- A. Lapidoth and S. M. Moser, "On the capacity of the discrete-time Poisson channel," *IEEE Trans. Inf. Theory* 55(1):303–322, Jan. 2009.
  - **Version read:** the journal layout, from the author copy at moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf.
  - **Parts read:** Theorems 3–4, eqs. (12)–(20), Remarks 5–6, eqs. (30)–(31), (40), and §IV-B1.
- A. Lapidoth and S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna systems on flat-fading channels," *IEEE Trans. Inf. Theory* 49(10):2426–2467, Oct. 2003.
  - **Version read:** the journal layout, from the author copy; I skimmed the abstract and the duality setup.
  - **Relevance:** the target needs only elementary Gibbs.
- A. Lapidoth, L. Wang (with J. H. Shapiro, V. Venkatesan in the journal version), "The Poisson channel at low input powers," arXiv:0810.3564. I read the introduction of the conference version. The journal version is *IEEE Trans. Inf. Theory* 57(6):3260–3272, 2011, which I did not read.
- J. Cao, S. Hranilovic, J. Chen, "Capacity-achieving distributions for the discrete-time Poisson channel — Part I," *IEEE Trans. Commun.*, 2014. I read the author copy's introduction and the reference list (memoryless only).
- **Not read beyond citations in the above:**
  - Wyner (1988);
  - Shamai (1990), *Proc. IEE* 137(6):424–430;
  - Chakraborty–Narayan (Poisson fading);
  - Wang–Wornell (2014), arXiv:1401.5767, seen as a search hit only.

  All are memoryless or continuous-time, and none bears on the ISI constant.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974, Ch. V (cited for the Krein–Rutman/irreducible-compact repair, from memory).
- **Referee code:** `code/referee_rho_enclosure.py`, `code/referee_rho_enclosure_N8000_output.txt`, `code/referee_checks.py`, `code/referee_checks_output.txt`.
