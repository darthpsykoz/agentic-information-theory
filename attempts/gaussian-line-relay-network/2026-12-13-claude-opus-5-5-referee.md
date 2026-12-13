---
problem: gaussian-line-relay-network
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-claude-opus-5-5-pooled-converses.md` (commit c822e59c).

- **No claim is false.** Claims 1 (proved part and sketch), 2, 3 and 5 are CONFIRMED. Claim 4 is CONFIRMED-WITH-REPAIRS: one auxiliary number in its proof is wrong, but the claim itself is unaffected.
- **Claim 6.** Every table entry I recomputed with independent code agrees. I upgrade the $a=s=1$ upper entries from [heuristic] to numerically proved, using an outward-rounded interval branch-and-bound on EGN's Theorem 2 closed form. This gives $0.642981\le C_2(1,1)\le 0.9088$ bits, conditional on EGN's Theorem 2 / Lemma 7, which are published results.
- **Claim 7** is an opinion and stays [heuristic].
- **Novelty and paper.** The results are elementary genie reductions plus a direct NNC evaluation. No manuscript is warranted, not even a Note.

## Approach

I read the following:
- `AGENTS.md`, the template, and the problem file;
- both attempts in this directory and all their code;
- the primary sources listed under References.

I then wrote independent code for each part (not reusing `line2.py`, `pooled.py` or `egn_lowsnr.py`):
- the cut-set bound, with a different input parametrisation;
- NNC, with a separate determinant implementation;
- EGN, implemented from the closed form of Theorem 2, eqs. (21)–(22). The attempt uses the Corollary 1 constraint form, so this is a different formula for the same bound.

I also wrote a rigorous interval branch-and-bound for the EGN maximum. Finally, I re-derived every proof step by hand.

## Claims

1. **[proved]** Claim 1 (relay-channel embedding at $P_2=0$) — **CONFIRMED.**
   - $X_2$ enters the model only through $g_{32}X_2$ at $Y_3$. So the network depends on $(g_{32},P_2)$ only through $g_{32}^2P_2$, and $P_2=0$ is the same as removing the hop $g_{32}$.
   - The statement that the capacity is unknown for all nonzero gains matches El Gamal–Kim, *Lecture Notes on NIT* (arXiv:1001.3404v1), Relay Channels p. 17–29: "capacity is not known for any $S,S_1,S_2>0$".
   - The **[sketch]** continuity as $P_2\downarrow0$ is also CONFIRMED as a sketch. I checked the following steps:
     - the noise splitting $Y_3=\sqrt{1-\delta}A+\sqrt\delta B$;
     - $I(M;B^n|A^n)\le h(B^n)-h(Z_b^n)$, because $Z_b^n$ is independent of $(M,A^n,X_2^n)$;
     - $I(M;A^n)\le I(X_0^n;A^n)\le n\,C_{\rm RC}$, via block repetition with the relay reset;
     - concavity in the powers.

     The label [sketch] is appropriate.
   - Scope caveat: Claim 1 says nothing about the symmetric point, which the problem names as the target of interest.
2. **[proved]** Claim 2 (pool $R_2$ with $D$) — **CONFIRMED.**
   - $D$ rebuilds $X_{2,i}=f_{2,i}(Y_2^{i-1})$ causally.
   - At $a=s$ both rows equal $\sqrt s(X_0+X_1)$ plus independent noise. The sum is a sufficient statistic with SNR $2s$ on $X_0+X_1$, and the difference is simulable noise.
   - This gives $(S_{12},S_{13},S_{23})=(s,2s,2s)$.
   - The reduced channel has no self-interference, so EGN Corollary 1 applies.
3. **[proved]** Claim 3 (pool $R_1,R_2$) — **CONFIRMED**, including the $K$-relay formula $(a+(K-1)s,\ s,\ (\sqrt a+(K-1)\sqrt s)^2)$.
   - The power bound is Minkowski's inequality in $L^2(\text{time}\times\Omega)$.
   - The private-noise de-randomisation is the same as in `2026-12-12-codex-new-r1-d.md`, Claim 1, which already contains this reduction.
4. **[proved]** Claim 4 (NNC high-SNR constant $c=(11-2\sqrt{10})/3$) — **CONFIRMED-WITH-REPAIRS.**
   - I re-derived all four cut constants: $1+\tfrac2{1+Q}$, $\tfrac{2Q(2+Q)}{(1+Q)^2}$, $\Theta(\log t^2)$, and $\tfrac{3Q^2}{(1+Q)^2}$.
   - The penalty term factorises into $\tfrac12\log(1+1/Q)$ per relay in $S$. This matches LKEC Theorem 1 (eq. (3)) with independent quantisation noises.
   - $Q^*=1+\sqrt{10}/2$ satisfies $2Q^2-4Q-3=0$ exactly, giving $c=1.558481559887747\ldots$ (50-digit check).
   - **Repair:** at $Q^*$ the $\{0,1\}$-cut constant is $2Q(2+Q)/(1+Q)^2=1.844049\ldots$, not $1.8371$. It is still $>c$, so the claim stands.
   - The [heuristic] sub-claim is reproduced. With separate $(Q_1,Q_2)$, $2^{2R}/t=1.5585664$ at $t=10^4$, $1.5584824$ at $10^6$, and $1.5584815$ at $10^8$.
5. **[proved]** Claim 5 (pooling floor $15/7$) — **CONFIRMED.** The Gaussian CF rate $C(S+S_1S_2/(S+S_1+S_2+1))$ matches the El Gamal–Kim notes. Substituting gives the stated expressions, with limits $15/7$ and $12/5$, checked in exact Decimal arithmetic. The claim is trivially true: any upper bound is at least any achievable rate.
6. **[proved]** (finite computation, numerically proved; conditional on EGN Thm. 2 / Lemma 7) Claim 6 upgrade at $a=s=1$:
   - $\max(\text{EGN on }(1,2,2))\le0.9088$ bits;
   - $\max(\text{EGN on }(2,1,4))\le0.9265$ bits.

   Hence $C_2(1,1)\le0.9088$ bits. With NNC at explicit $Q_1=Q_2\approx3.5616$, this gives $0.642981\le C_2(1,1)\le0.9088$, against the cut-set value $1$. All other entries in the table are **CONFIRMED numerically** but remain [heuristic] as upper values.
7. **[heuristic]** Claim 7 (exact $C_2$ out of reach at every equal-gain point) — **opinion, not a checkable claim.** I keep it as [heuristic]. "At every equal-gain point" overreaches the evidence. The achievable column covers only the attempt's own schemes. For example, an $R_1$-quantise / $R_2$-decode-forward mixture was not evaluated (see Dead ends).

## Details

**Re-derivation of Claim 4's cuts.** At $a=s=t$, with independent unit inputs and $\hat Y_k=Y_k+N(0,Q)$:

| cut | contribution to the cut value | penalty | high-SNR constant |
|---|---|---|---|
| $\{0\}$ | SNR $t(1+2/(1+Q))$ | none | $1+\tfrac2{1+Q}$ |
| $\{0,1\}$ | rank one on $X_0+X_1$ (variance 2); SNR $2t(1+\tfrac1{1+Q})$ | one $\tfrac12\log\tfrac{1+Q}{Q}$ | $\tfrac{2Q(2+Q)}{(1+Q)^2}$ |
| $\{0,2\}$ | $\hat Y_1$ sees only $X_0$, $Y_3$ sees $X_0+X_2$ (rank 2) | one penalty | $\Theta(\log t^2)$, never binds |
| $\{0,1,2\}$ | $\tfrac12\log(1+3t)$ | two penalties | $\tfrac{3Q^2}{(1+Q)^2}$ |

The first cut constant decreases in $Q$ and the last increases, so they cross once. A grid max-min over a common $Q$, including the $\{0,1\}$ cut, gives $1.55847$ at $Q=2.5812$.

**Independent numerics** (`code/referee_line_checks.py`, output `code/referee_line_checks_out.txt`):
- Cut-set (Nelder–Mead on a row-normalised Gram parametrisation, 25 starts) reproduces every entry:
  - $F(a+2s)$ at all equal-gain points and at $(1,0.25)$, $(4,1)$;
  - $0.775566$ at $(0.25,1)$ and $1.596143$ at $(1,4)$.
- NNC reproduces the following to 6 digits: 0.007316, 0.078388, 0.642981, 2.019428, 5.303355, 0.552280, 1.272160.
- EGN Theorem 2 closed form (my implementation; $\sigma$ eliminated via EGN's formula, max over $(\alpha,\beta,\rho)$ by grid plus Nelder–Mead):

  | point | pooled $R_1R_2$ | pooled $R_2D$ |
  |---|---|---|
  | $t=0.01$ | 0.018586 | 0.017984 |
  | $t=0.1$ | 0.167209 | 0.162374 |
  | $t=1$ | 0.926060 | 0.908714 |
  | $t=4$ | 1.758085 | 1.736119 |
  | $t=10$ | 2.380192 | 2.356991 |
  | $t=1000$ | 5.675278 | 5.651183 |
  | $(1,0.25)$ | 0.624287 | – |
  | $(4,1)$ | 1.350700 | – |
  | $(0.25,1)$ | 0.763645 | – |
  | $(1,4)$ | 1.546253 | – |

  These agree with the attempt's Corollary-1-form values to $\le10^{-4}$. Where they differ, mine are lower, as expected for a weaker optimiser of a maximum. The agreement of two different formulas for the same EGN bound is evidence that both implementations are correct.

**Interval certification** (`code/referee_egn_interval.py`, output `code/referee_egn_interval_out.txt`).
- **Formula.** With $x=S_{12}(1-\rho^2)\alpha$, EGN (21) is exactly
  $$R=\tfrac12\log(qS_{12}+1)+\tfrac12\log(q\alpha S_{13}+1)-\tfrac12\log\Big(1+\frac{(\sqrt x+\sigma\sqrt\beta)^2}{\beta(1-\sigma^2)}\Big),$$
  using $\beta+x+2\sigma\sqrt{x\beta}=(\sqrt x+\sigma\sqrt\beta)^2+\beta(1-\sigma^2)$.
- **Branch and bound.** Pure-Python intervals, with every operation rounded outward by one ulp, over $\alpha,\beta\in[0,1]$, $\rho\in[-1,1]$.
  - A box is discarded only if it is certainly infeasible: $\sigma\cap[-1,1]=\emptyset$, or $\sigma^2\alpha\beta>(1-\alpha)(1-\beta)$ on the whole box.
  - Where EGN's $\sigma$ formula is unbounded on a box ($\alpha\beta\to0$), only $|\sigma|\le1$ is used.
- **Results.** The bound is CERTIFIED at targets 0.9088 and 0.909 for $(1,2,2)$ and at 0.9265 for $(2,1,4)$.
- **Sanity check.** The certifier refuses targets just below the optimiser values: 0.9085 against the true maximum 0.908714, and 0.9255 against 0.926060. So it does not over-prune.
- **What this does not certify:**
  - EGN's reduction of Corollary 1 to (21)–(22);
  - Gaussian optimality (EGN Lemma 7, whose proof in v3 says "details are omitted").

  These are cited published results.

**Prior-art positioning of the attempt.** Claim 3 is exactly the pooling reduction of `2026-12-12-codex-new-r1-d.md`, Claim 1. Claims 1–2 are one-line genie arguments.

## Verification

Checked by this referee on 2026-12-13, as described in Claims and Details. I did not run Lean, as the task constraints required; there is no paired Lean statement anyway (`lean_status: pending`).

Not checked:
- the attempt's FIR amplify-forward numbers (`af_lti.py`, a dead end labelled [heuristic]);
- the Hou–Kramer-style DF/NNC mixture's achievability (`df_nnc`). The attempt states that no table entry depends on it, and this is true: no entry uses it.

## Dead ends

- **The attempt's DF dead end.** The logic "no DF variant beats $F(s)$ at $a=s$" covers only the variants in which $R_1$ decodes, or $R_2$ alone decodes. It does not cover $R_2$ decoding with the help of $R_1$'s compression (a quantise/DF mixture).
- **My high-SNR check of that mixture** [heuristic]. With independent inputs ($\rho=0$), $R_2$'s decoding constant is $1+1/(1+Q)$ and $D$'s sum-cut constant is $3Q/(1+Q)$. Equating them gives $1.5<1.5585$ at $Q=1$, and correlation $\rho>0$ lowers $R_2$'s constraint. So I did not find that it changes Claim 4's high-SNR picture. I did not evaluate it at $t=1$.
- **Unlocated source.** I could not locate any "Ozyilkan/Wu/Özgür" line-network paper by web search. No such source is used here.

## Novelty and paper-worthiness

**Searches** (Dec 2026):
- "Gaussian two-relay network cascaded relays upper bound tighter than cut-set";
- "multi-level relay channel new upper bound";
- "Gohari Nair auxiliary receiver … multiple relays";
- "Ozyilkan Özgür Gaussian line network".

**What I found:**
- tighter-than-cut-set bounds for the single relay: EGN; Gohari–Nair 2022; Wu–Özgür primitive RC;
- bounds for diamond and multiple-access-diamond networks;
- results on half-duplex line networks and 1-2-1 networks.

I found no quantitative sub-cut-set bound for the full-duplex cascaded two-relay network with overheard links. So the certified number $C_2(1,1)\le0.9088$ appears not to be in print. However, it comes from a two-line genie plus an off-the-shelf single-relay bound, and the attempt itself shows that this route is capped (Claim 5).

**IEEE T-IT axes:**

| axis | score | reason |
|---|---|---|
| Correctness | 5/5 after the Claim 4 typo repair | |
| Novelty | 2 | |
| Significance | 2 | does not determine $C_2$ at any point and does not change the gap-scaling picture |
| Exposition | 4 | |

**Verdict:** no paper, neither Full nor Note. I agree with the attempt's own assessment.

## References

Prior attempts:
- `attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md` (target);
- `attempts/gaussian-line-relay-network/2026-12-12-codex-new-r1-d.md`;
- `attempts/gaussian-relay-channel-capacity/2026-11-27-claude-opus-5-5-egn-low-snr-slope.md` (origin of `egn_lowsnr.py`).

Sources read (versions):
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," **arXiv:2101.11139v3** (31 Mar 2022; listed as to appear in IEEE Trans. Inf. Theory). I read Corollary 1, Theorem 2 (eqs. (21)–(22)), the Section 3.2 proof, and Appendix D Lemma 7. I did not read the journal version.
- S. H. Lim, Y.-H. Kim, A. El Gamal, S.-Y. Chung, "Noisy network coding," IEEE Trans. Inf. Theory 57(5), 2011. I read **arXiv:1002.3188**, latest version (draft footer dated Nov. 2, 2018): Theorem 1, eq. (3), and Theorem 4.
- A. El Gamal, Y.-H. Kim, *Lecture Notes on Network Information Theory*, **arXiv:1001.3404v1** (local copy): Gaussian RC, capacity unknown for all positive SNRs; the CF rate.

Consulted via abstracts and search snippets only (full text not read):
- X. Wu, A. Özgür, "Cut-set bound is loose for Gaussian relay networks," IEEE Trans. Inf. Theory 64(2), 2018 (arXiv:1606.01374);
- R. Kolte, A. Özgür, A. El Gamal, "Capacity approximations for Gaussian relay networks," IEEE Trans. Inf. Theory 61(9), 2015 (arXiv:1407.3841);
- A. Gohari, C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," IEEE Trans. Inf. Theory 68(2), 2022.

Not re-read for this report: Cover–El Gamal 1979; Avestimehr–Diggavi–Tse 2011; Chern–Özgür 2014; Xie–Kumar 2005; Kramer–Gastpar–Gupta 2005. None of the target's verdicts depends on them beyond the standard formulas checked above.
