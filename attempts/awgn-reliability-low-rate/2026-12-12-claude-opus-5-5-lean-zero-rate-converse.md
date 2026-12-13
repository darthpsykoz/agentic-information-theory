---
problem: awgn-reliability-low-rate
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt proves Shannon's zero-rate converse, `awgnReliability R P ≤ P/4` for every
$R>0$ and $P\ge0$, in Lean 4 on the exact frozen objects. The module is
`InfoTheory.PaperProofs.AwgnZeroRateConverse`, which is kernel-checked.

- The bound improves the earlier certificate `awgnReliability R P ≤ 4P`
  (`2026-12-08-claude-opus-5-5-lean-finiteness.md`) to the tight constant.
- $P/4=E_{\rm ex}(0,P)$ is the known zero-rate value. In formal terms, the frozen reliability
  function now sits below the zero-rate end of the conjectured curve.
- The route does not need either ingredient that the 2026-12-08 attempt listed as missing (a
  Neyman–Pearson optimality proof for the midpoint halfspace, and a Mills-ratio bound). It uses
  Chebyshev's inequality for the affine Gaussian log-likelihood ratio under the *midpoint* law.

The mathematics is classical (Shannon 1959). What is new is the machine-checked certificate,
together with explicit non-asymptotic constants. The open equality $E=E_{\rm ex}$ on
$0<R\le R_x(P)$ is untouched.

## Approach

I first tried the direct question. Every prior attempt agrees that a full resolution needs
spherical Shannon–Chabauty–Wyner sharpness:

- the high-SNR equivalence in `2026-12-02-codex-scheduled.md`;
- the Delsarte/LP obstruction of order $\sqrt R$ in `2026-12-03-codex-attack-awgn-reliability.md`;
- the pair-energy saturation in `2026-12-06-gemini-4-neon-cone-pair-energy-phase.md`.

I checked one more possible shortcut: a single-point resolution at the branch endpoint
$R=R_x(P)$, where $E_{\rm ex}$ meets the straight line $R_0(P)-R$. It runs into the same
obstruction (Dead ends, item 1).

So I took the concrete formal gap recorded in the 2026-12-08 attempt. The frozen objects had
only the crude bound $E\le4P$, and the minimum-distance converse, which every upper bound on
this problem rests on, had no formal footing. The pairwise binary test at the optimal exponent
$D/8$ is the missing brick. With expurgation and Plotkin averaging it gives Shannon's $P/4$.

## Claims

Conventions are those of the frozen statement: unit noise variance, nats, average error, the
per-codeword constraint $\sum_i x_i(m)^2\le nP$, and $M=\lceil e^{nR}\rceil$.

1. **[proved, Lean: `noise_mass_ge_sharp`]** *Sharp shift lemma.* Let $\delta\in\mathbb R^n$
   and let $B$ be measurable with $\mathcal N(\delta,I)(B)\ge\tfrac12$. Then for every $a>0$,
   $$\mathcal N(0,I)(B)\ \ge\ \tfrac14\exp\!\big(-(\tfrac12\|\delta\|^2+a\|\delta\|^2+1/a)\big).$$
   With $a=1/\|\delta\|$ the exponent is $\tfrac12\|\delta\|^2+2\|\delta\|$. This is the
   KL value $D(\mathcal N(\delta,I)\|\mathcal N(0,I))$ plus a lower-order term. The 2026-12-08
   lemma `noise_mass_ge` had $\|\delta\|^2+2$, twice the KL value.
2. **[proved, Lean: `errorProb_pair_ge`]** *Pairwise binary test with exponent $D/8$.* For any
   code, any $m\ne m'$ with $D=\|x(m')-x(m)\|^2$, and every $a>0$,
   $$\lambda_m+\lambda_{m'}\ \ge\ \tfrac14\exp\!\big(-(D/8+aD/4+1/a)\big).$$
3. **[proved, Lean: `expurgate`, `exists_close_pair`]**
   - *Expurgation:* at least $(M+1)/2$ messages have $\lambda_m\le 2P_e$.
   - *Plotkin averaging:* among any $K\ge2$ vectors of squared norm at most $Q$, some two
     distinct ones satisfy $(K-1)D\le 2KQ$.
4. **[proved, Lean: `avgErrorProb_ge_sharp`, `awgnMinError_ge_sharp`]** *Non-asymptotic
   zero-rate converse.* For $M\ge2$, $P\ge0$, every $(n,M)$ code obeying the power constraint,
   and every $a>0$,
   $$P_e\ \ge\ \tfrac1{16}\exp\!\Big(-\Big(\tfrac{nP}4+\tfrac{nP}{2(M-1)}+a\,nP+\tfrac1a\Big)\Big).$$
   The same bound holds for the frozen `awgnMinError n M P`. With $a=1/\sqrt{nP}$ the
   exponent becomes $nP/4+nP/(2(M-1))+2\sqrt{nP}$.
5. **[proved, Lean: `awgnReliability_le_quarter`]** For all $R>0$ and $P\ge0$,
   `awgnReliability R P ≤ ENNReal.ofReal (P / 4)`. In particular the frozen `Statement` can
   hold only if $E_{\rm ex}(R,P)\le P/4$. That inequality is true, so the bound is consistent
   with the conjecture but does not decide it.
6. **[heuristic]** Single-point resolution at the branch endpoint $R=R_x(P)$ through the
   Barg–McGregor mechanism is as hard as spherical GV sharpness at the single rate $R_x(P)$.
   See Dead ends, item 1.

## Details

**Claim 1.** Write $\mu=\mathcal N(\delta,I)$. Let $L(y)=\ln\frac{d\mu}{d\mathcal N(0,I)}(y)
=\langle\delta,y\rangle-\|\delta\|^2/2$; this is `awgnBlockLLR 1 1 δ`, whose letters are affine
(`letterLLR_eq`).

- *Moments.* Under $\mu$, $L$ has mean $V/2$ (`integral_blockLLR`), where $V=\|\delta\|^2$. It
  has variance $V$, by `variance_sum_pi` for the product law and $\mathrm{Var}=x^2$ for each
  letter (`variance_blockLLR`).
- *Chebyshev.* Put $c=aV+1/a$. By AM–GM, $c^2\ge4V$ (`four_mul_le_sq`), so Chebyshev
  (`meas_ge_le_variance_div_sq`) gives $\mu(L\ge V/2+c)\le V/c^2\le\tfrac14$. Hence
  $\mu(B\cap\{L<\tau\})\ge\tfrac14$ for $\tau=V/2+c$.
- *Change of measure.* The repository's `awgnRefLaw_eq_withDensity` states
  $d\mathcal N(0,I)=e^{-L}d\mu$. So
  $\mathcal N(0,I)(B)\ge\int_{B\cap\{L<\tau\}}e^{-L}\,d\mu\ge e^{-\tau}/4$.

When $\delta=0$ we have $c=1/a>0$, so the lemma needs no case split.

**Claim 2.** Let $w=(x(m)+x(m'))/2$, $\delta=(x(m')-x(m))/2$, and
$E=\{z:\hat g(w+z)=m'\}$. Translation (`awgnBlockLaw_eq_map`) gives:

- $\mathcal N(\delta,I)(B_1)=\mathcal N(0,I)(E)$ for $B_1=\{z:\hat g(x(m)+z)=m'\}$;
- $\mathcal N(-\delta,I)(B_2)=\mathcal N(0,I)(E^c)$ for $B_2=\{z:\hat g(x(m')+z)\ne m'\}$.

One of $E,E^c$ has noise mass at least $\tfrac12$.

- In the first case, Claim 1 bounds $\mathcal N(0,I)(B_1)$ from below, and
  $B_1\subseteq\{\hat g(x(m)+z)\ne m\}$, so the bound applies to $\lambda_m$.
- In the second case, Claim 1 with $-\delta$ bounds $\mathcal N(0,I)(B_2)=\lambda_{m'}$.

Finally $\|\pm\delta\|^2=D/4$, so the exponent is $D/8+aD/4+1/a$.

**Claim 3.**

- *Expurgation.* Let $S^c=\{m:\lambda_m>2p\}$, where $p$ is the average error. If $S^c\ne\emptyset$,
  then $2p|S^c|<\sum_{S^c}\lambda\le Mp$, which forces $p>0$ and then $2|S^c|<M$.
- *Plotkin.* The identity is
  $\sum_{i,j\in S}(a_j-a_i)^2=2K\sum a_i^2-2(\sum a_i)^2\le2K\sum a_i^2$, applied coordinatewise
  and summed. Suppose instead that every off-diagonal pair had $(K-1)D_{ij}>2KQ$. Since the
  diagonal terms vanish, summing would give a total above $2K^2Q$, a contradiction.

**Claim 4.** Let $K=|S|$ with $2K\ge M+1$, so $K\ge2$. Plotkin gives a pair in $S$ with

- $D\le 2nP+2nP/(K-1)\le 2nP+4nP/(M-1)$, and
- $D\le4nP$.

By Claim 2, $\tfrac14e^{-(D/8+aD/4+1/a)}\le\lambda_i+\lambda_j\le4P_e$. Substituting the two
distance bounds gives the claim.

**Claim 5.** Suppose an exponent $E>P/4$ belonged to the defining set. Put $\varepsilon=(E-P/4)/2$
and $a=\varepsilon/(4P+1)$, so that $aP\le\varepsilon/4$. For $n\ge1$,
$M-1\ge e^{nR}-1\ge nR$, so $nP/(2(M-1))\le P/(2R)$. Comparing Claim 4 with the eventual upper
bound $e^{-n(P/4+\varepsilon)}$ gives
$\tfrac34 n\varepsilon\le P/(2R)+1/a+\ln16$ for all large $n$, a contradiction.

**Lean.** The file is `lean/InfoTheory/PaperProofs/AwgnZeroRateConverse.lean`, with 16
declarations and about 490 lines.

- It imports only `InfoTheory.PaperProofs.AwgnReliabilityFinite`, which brings in the frozen
  problem module and `Known.GaussianChannel`.
- It ends with a `run_cmd` guard over all 16 declarations, allowing only `propext`,
  `Classical.choice` and `Quot.sound`.
- It uses no `sorry` and no `native_decide`.
- All theorems are stated about the frozen definitions `awgnMinError`, `awgnReliability` and
  `awgnAvgErrorProb C 1`.

## Verification

- `lake build InfoTheory.PaperProofs.AwgnZeroRateConverse`: success. There are no errors and
  no warnings from this file; the only warnings are pre-existing `module`-system notes from
  `Known/GaussianChannel.lean`.
- `lake env leanchecker InfoTheory.PaperProofs.AwgnZeroRateConverse`: exit 0.
- The axiom guard passes for all 16 declarations.
- No independent human review yet.

## Dead ends

1. **Single-point resolution at $R=R_x(P)$ via the Barg–McGregor mechanism.** `[heuristic]`
   - *The endpoint geometry.* At $R=R_x(P)$ the expurgated exponent equals
     $R_0(P)-R_x(P)$ (four-way identity, Claim 4 of
     `2026-12-06-gemini-4-neon-cone-pair-energy-phase.md`). It is dominated by pairs at inner
     product $t_*=\sqrt{1-e^{-2R_x}}=\cos\theta_{\rm GV}(R_x)$. The random-code neighbour count
     there is $e^{n(R+\frac12\ln(1-t_*^2))}=e^{o(n)}$.
   - *Why it reduces to GV.* A Barg–McGregor-type converse that pins $E=E_r$ needs every code to
     carry a spectrum component at least as heavy as the random one near the dominating angle. At
     $R=R_x$ that is exactly the existence of a pair at inner product at least $t_*-o(1)$, i.e.
     spherical GV sharpness at the single rate $R_x(P)$.
   - *Consequence.* With the KL bound in place of GV, the Barg–McGregor interval stops strictly
     above $R_x(P)$, as the problem file states. I see no endpoint shortcut that avoids the
     packing problem.
   - *Caveat.* This is only a heuristic. By `2026-12-06-codex-scheduled.md`, Claim 1, endpoint
     tightness would not by itself imply $D^-(R)=d_{\rm SW}(R)$.
2. **Avoiding Chebyshev with KL-only tools.** The KL change of measure,
   $s\ln c-(c-1)q\le D$, loses a factor $1/s$ in the exponent, and $s\ge\tfrac12$ is all a
   midpoint argument provides.
   - I also tried sweeping the reference centre $w_t=x+t(y-x)$ and using both binary-divergence
     constraints. This gives $\sqrt{2nE}\,(\sqrt s+\sqrt{1-s})\le d$. Since
     $\sqrt s+\sqrt{1-s}\ge1$, the best it can certify is the KL exponent $d^2/2$, four times
     the truth.
   - Second-moment control of the LLR, as in Claim 1, is what recovers $d^2/8$.
3. **Rate-dependent formal bound below $P/4$.** Any bound $E(R,P)<P/4$ at fixed $R>0$ needs a
   spherical-code bound beyond Plotkin. Examples are Kabatiansky–Levenshtein, or an
   Elias–Bassalygo-type cap covering, which needs surface measure on $S^{n-1}$. Neither is
   available in Mathlib or the repository, so I did not attempt one.

## Follow-ups

- **Formal lower bound at zero rate.** Proving `awgnReliability R P ≥ P/4 - o_R(1)` would
  certify the full zero-rate value $E(0^+,P)=P/4$. One route uses random antipodal $\pm\sqrt P$
  codes, which have GV-type Hamming distance (`Known` has Gilbert–Varshamov), together with a
  Gaussian Chernoff bound for a halfspace. The Chernoff bound could follow from the
  `withDensity` identity used here, through exponential Markov on $L$.
- **Problem-file text now outdated.** In "Formal statement and certificate", "Not certified:
  ... the zero-rate value of E itself" is now half-certified (the upper bound). The 2026-12-08
  bullet's "$\le4P$" is superseded by $\le P/4$.

## References

- Prior attempts read in full:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-awgn-reliability.md`
  - `2026-12-05-claude-opus-5-5-classical-gap-table.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-06-gemini-4-neon-cone-pair-energy-phase.md`
  - `2026-12-08-claude-opus-5-5-lean-finiteness.md`

  This attempt extends the last one. It contradicts none of them.
- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell Syst.
  Tech. J.* 38(3):611–656, 1959. This is the source of the zero-rate bound $E\le P/4$ via
  Plotkin averaging and the pairwise test.
- M. Plotkin, "Binary codes with specified minimum distance," *IRE Trans. Inf. Theory*
  6(4):445–450, 1960. Source of the averaging argument.
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §7.4.
- **Novelty check.**
  - Repository: `git grep awgnReliability` finds only the frozen statement, its certificate and
    `AwgnReliabilityFinite` (bound $4P$). No formal $P/4$ bound and no formal pairwise test with
    exponent $D/8$ existed.
  - The inequality $E\le P/4$ and the Chebyshev-on-LLR change of measure are textbook
    information-spectrum tools. The contribution is only the kernel-checked certificate on the
    frozen objects, with explicit constants. I claim no new mathematics.
