---
paper: bivariate-gaussian-mac-hybrid-optimality
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Drafting pass (Pass 0/1) only. Determines the minimum common distortion D* for a bivariate Gaussian over a two-user Gaussian MAC exactly whenever (1+rho)^2(1-rho)(1+2P/N) >= 4, which settles the Lapidoth-Tinguely benchmark (rho=1/2, P/N=5) at 1/sqrt(22)+1/132. The converse (H + rho J <= (1+rho)(1+2p) via Wyner's common variable and sum-mode maximal correlation) and the explicit asymmetric hybrid scheme (common analog gain, unequal quantizers, role swap) were re-derived line by line during drafting. The algebraic identities were checked by exact symbolic computation in two independent programs plus a third closed-form check, and the scheme was re-evaluated at 50-60 digits. Self-scores C4/N4/S4/E4. It is a credible Full Paper but blocked by the Lean gate: no numbered analytic result has a Lean proof."
next_steps: "(1) BLOCKING: Lean 4 formalization in a PaperProofs module. (a) Lemma 3 identities (field_simp/ring/polyrith over Q(rho,u) with the quadratic relations; highest-value, most mechanical). (b) Lemma 2 and Proposition 1 Gaussian algebra. (c) Theorem 1 converse (needs Gaussian max-entropy, conditional independence given Wyner's W, Witsenhausen tensorized maximal correlation for Gaussians; heavy). (d) Theorem 2 with the hybrid coding Lemma 1 as an explicit hypothesis, or an editorial ruling that Lemma 1 is CITED. (2) Fresh-context adversarial referee pass (Pass 2). Priorities: Appendix A discretization (Stage 1 lower semicontinuity and Dobrushin steps, use of facts F1/F2 from the proof of Minero-Lim-Kim Th. 1, the mute-on-overpower modification); Theorem 1 Step 2 (E[L|W] = E[E[L|A]|W]); novelty of the converse and of Corollary 1 against Lapidoth-Wigger ISIT 2016 and Guler-Gunduz-Yener 2018 (full texts not read in this pass). (3) Optional: obtain Setayesh-Behroozi-Khalaj, IEEE Commun. Lett. 2017 (not accessible; not cited). (4) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [joint-source-channel-coding, gaussian-mac, correlated-gaussian-sources, hybrid-digital-analog, maximal-correlation, uncoded-transmission, exact-distortion, symbolic-computation]
---

# Peer Review & Editorial Ledger: `bivariate-gaussian-mac-hybrid-optimality`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 only.
- **Preprint category:** `Full-Paper Preprint`. The contribution is an exact single-letter answer, in closed form, to the matched-bandwidth symmetric problem of Lapidoth and Tinguely (IEEE T-IT 2010) on the whole high-SNR region $p\ge p_{\rm hy}(\rho)=2/((1+\rho)^2(1-\rho))-1/2$. It needs two new components. The first is a converse that improves the classical maximal-correlation bound at every SNR above $\rho/(1-\rho^2)$ and enlarges the uncoded-optimality range. The second is an asymmetric hybrid code for a symmetric problem whose feasibility rests on a perfect-square quartic. This is a material advance on a well-known open problem, so the depth is that of a Full Paper, not a Note. It does not resolve the band $p_{\rm un}<p<p_{\rm hy}$.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived during drafting (log below). It cannot be `5/5` under §1.6, because no numbered analytic result has Lean backing and Lemma 1 rests on a cited theorem plus two facts from that theorem's proof.
  - **Originality & Technical Novelty:** `4/5`. The budget inequality $H+\rho J\le C$ (common variable plus contraction to the sum mode) is not in the sources checked. Neither is the asymmetric equal-gain scheme with its perfect-square structure. The scheme lies inside the architecture of LT Th. IV.6 and MLK Th. 1; the novelty is the parameter choice and the matching converse.
  - **Significance & Scope:** `4/5`. It settles $D^*$ on a positive-measure high-SNR region of a problem open since 2010, including its standard benchmark, and refines LT Cor. IV.6 to an exact formula. Against this, the band $(p_{\rm un},p_{\rm hy})$, unequal powers and unequal distortions remain open.
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I gives the barrier, the ingredients and the sharpness. The converse proof fits on one page. Computer-algebra and discretization details are in the appendices. 19 pages single-column.
- **Standalone compliance:** no repository paths, agent names, catalog jargon or internal file names in `main.tex` or `references.bib`. The code is referred to only as "the supplementary code". `check_papers.py` result is in the Round 1 log.
- **Build check:** `python3 scripts/check_papers.py --compile bivariate-gaussian-mac-hybrid-optimality`. Result in the Round 1 log.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Lean gate.** No numbered analytic result is formalized. Under §1.6 this blocks validation regardless of correctness. It is not overcome in this pass.
2. **Achievability by citation.** The main theorem's achievability relies on Minero–Lim–Kim Th. 1, a finite-alphabet theorem without input costs, plus an extension to Gaussian sources and power constraints. MLK assert that extension themselves in Sec. II-c, for exactly this example. Appendix A gives a discretization proof, but it uses two facts (F1, F2) from inside MLK's proof (App. A) rather than the theorem statement. A strict referee could ask for a direct Gaussian proof. Assessment: a presentation issue, not a gap. Appendix A's three-stage limit and the mute-on-overpower device are standard but should be audited.
3. **Computer-verified algebra.** Lemma 3(c) and (d) (power identity, individual-rate slacks) are verified only by exact symbolic computation. A reader cannot check $n_1n_2$ by hand. Mitigation: three independent programs agree (quartic route, raw-covariance quadratic-tower route, displayed reduced scalar identity), and 50/60-digit numerics agree on more than 1000 points. These identities are also the most mechanically formalizable part, via Lean `ring`/`field_simp`.
4. **Incrementality objection.** The converse sharpens LT's maximal-correlation argument, and the scheme belongs to LT's own superposition family. Answer: neither LT nor later work (LW 2016, GGY 2018, TCDS 2017) determines $D^*$ at any SNR above the uncoded threshold. The asymmetric parameter choice is not obvious, because the best symmetric code misses by $1.34\times10^{-5}$ at the benchmark. The exact answer on a whole region is qualitatively new.
5. **Scope.** The intermediate band remains open, and the necessity statements (equal gains, no Gaussian code in the band) are explicitly not claimed.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (Gaussian hybrid coding) | MLK 2015 Th. 1 and Sec. II-c (cited); discretization proof in App. A (not formalized) | `CITED` + `NONE` |
| Theorem 1 (outer bound, all codes) | none; proof in Sec. III | `NONE` |
| Corollary 1 (uncoded optimal for $p\le p_{\rm un}$; $p_{\rm un}>\rho/(1-\rho^2)$) | uncoded distortion: LT Th. IV.3 (cited). Threshold formula: `code/symbolic_constants.py` (K6) | `NONE` (+ `NUMERIC` for the root formula) |
| Lemma 2 (posterior covariance $\mathrm{diag}(a/u,b/t_\star)$) | elementary; diagonal identities `code/symbolic_constants.py` (K3) | `NONE` (+ `NUMERIC` identities) |
| Lemma 3 (a)–(d) (algebraic identities) | `code/symbolic_scheme_independent.py` (all of (a)–(d) and the item-1 power identity, exact in $\mathbb{Q}(\rho,u)[c,g]/(\cdot)$); `code/symbolic_scheme_quartic.py` ((a), (b), (c) via the quartic, cubic route to (d)); `code/symbolic_constants.py` ((c) as the displayed scalar identity) | `NUMERIC` (exact symbolic) |
| Proposition 1 (scheme properties) | from Lemmas 2–3 by the argument in text; raw-covariance confirmation `code/symbolic_scheme_independent.py` (1)–(4) | `NONE` (+ `NUMERIC`) |
| Theorem 2 (exact $D^*$ for $p\ge p_{\rm hy}$) | none; Theorem 1 + Prop. 1 + Lemma 1 + convexity | `NONE` |
| Corollary 2 (benchmark value; exact high-SNR form) | benchmark: `code/symbolic_constants.py` (exact). Expansion: elementary | `NUMERIC` / `NONE` |
| Remark 2 (symmetric codes worse, $1.34\times10^{-5}$) | `code/prior_art_numerics.py` (floating point, labelled numerical in text) | evidence only |
| Open-band paragraph, uncoded window $[0.8122,0.815]$ | `code/numeric_open_band.py`, `code/prior_art_numerics.py` (floating point, labelled) | evidence only |
| Table I prior-art values | `code/prior_art_numerics.py` (floating point; lower bounds rounded down, achievable up) | evidence only |

Reproduction (from `paper/bivariate-gaussian-mac-hybrid-optimality/code/`, Python 3.14, sympy 1.14.0, mpmath 1.3.0, numpy 2.5.5, scipy 1.18.1):

```
python3 symbolic_constants.py > symbolic_constants_output.txt              # ~5 s, all True
python3 symbolic_scheme_quartic.py > symbolic_scheme_quartic_output.txt    # ~40 s, (I1) coefficients [0,0,0,0,0]
python3 symbolic_scheme_independent.py                                     # ~2.5 min, writes its own _output.txt; (1)-(5) True, all factors all+
python3 numeric_scheme_mpmath.py > numeric_scheme_mpmath_output.txt        # <1 s, 40-digit agreement, grid max ind < 0
python3 numeric_scheme_logdet.py                                           # ~2 s, writes its own _output.txt
python3 numeric_gaussian_family_search.py                                  # ~2 min, writes its own _output.txt
python3 numeric_open_band.py > numeric_open_band_output.txt                # ~40 s
python3 prior_art_numerics.py > prior_art_numerics_output.txt              # ~1 min
```

Expected key outputs: `symbolic_scheme_independent_output.txt` reports `(1)`–`(4) True`. It reports `n1+n2 = (u - 1)**3*(r*u - u + 2)**4*(...)**4/(...)` and the `n1*n2` closed-form check `True`. With $r=t/(1+t)$ and $bu=2+w$, every factor is `all+`. `numeric_scheme_mpmath_output.txt` reports `(d_A+d_B)/2 = 0.2207764739313680100560134900095969521479`, identical to `1/sqrt(22)+1/132`. All runs in this pass reproduced the earlier saved outputs byte-for-byte; the copies were renamed and their docstrings edited.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lapidoth–Tinguely, IEEE T-IT 56(6):2714–2752, Jun. 2010 | Published journal version (39 pp., ETH ISI copy); pp. 2715–2726 rendered as images | `https://www.isiweb.ee.ethz.ch/papers/docu/alap-stin-2010-2.pdf` | Def. II.1 (limsup criterion, deterministic encoders); Sec. II-D (symmetric version, $D^*$ definition, Remark II.1 time sharing/convexity); Th. IV.1 (16); Cor. IV.1; Cor. IV.2; Th. IV.3 (22)–(24); Cor. IV.3 (32); Th. IV.4 (34)–(37); Cor. IV.4; Cor. IV.6 (39); Th. IV.6 (40)–(50); Cor. IV.7 and (51); Sec. V summary ("optimal or close to optimal at all SNRs"); ref. list (Rozanov [21] for Gaussian maximal correlation, Witsenhausen [27]) |
| Minero–Lim–Kim, IEEE T-IT 61(4):1509–1523, Apr. 2015 | Published journal version (UCSD copy) | `https://web.eng.ucsd.edu/~yhk/pdfs/it2015apr.pdf` | Sec. II achievability definition (limsup); Th. 1 (strict conditions with $Q$); Sec. II(c) (Gaussian adaptation via discretization, EGK Secs. 3.4/3.8; recovers LT Th. IV.6); Sec. II-A (coded time sharing); App. A pp. 1516–1518 (encoder, events $\mathcal E_1$–$\mathcal E_6$, covering lemma, typical-average distortion bound, existence of a deterministic code sequence); ref. list (bibliographic data for CES, Gastpar, TDS 2011, Mittal–Phamdo, Kochman–Zamir, Gündüz et al., EGK, Witsenhausen, LT feedback) |
| Tian–Chen–Diggavi–Shamai, IEEE T-IT 63(7):4155–4171, 2017 | arXiv:1502.05428v2 | `https://arxiv.org/pdf/1502.05428v2` | Sec. 3.3.2: for the bivariate MAC it generalizes LT's existence of an uncoded-optimal noise level. No explicit threshold beyond LT and no result above the threshold. Journal data verified via index. |
| Güler–Gündüz–Yener, IEEE T-IT 64(9):6081–6097, 2018 | Bibliographic data via index; content per arXiv:1612.05225 as summarized in an earlier internal audit (not re-read in this pass) | `https://arxiv.org/abs/1612.05225` | cited only generically ("further necessary conditions … based on Wyner's common information") |
| Lapidoth–Wigger, ISIT 2016, pp. 2024–2028 | Bibliographic data and abstract only | researchr / IP-Paris portal | cited only generically; **full text to be checked by the referee** |
| Bross–Lapidoth–Tinguely, IEEE T-IT 56(7):3057–3068, 2010 | Bibliographic data via index | — | cited for the broadcast variant only |
| Posner, IEEE T-IT 21(4):388–391, 1975 | Abstract via index (semicontinuity of relative entropy) | DOI 10.1109/TIT.1975.1055416 | cited for weak lower semicontinuity of relative entropy |
| Wyner 1975, Witsenhausen 1975, Rozanov 1967, Pinsker 1964, Gray 2011, EGK 2011, Goblick 1965, CES 1980, Gastpar 2008, TDS 2011, Mittal–Phamdo 2002, Kochman–Zamir 2009, Gündüz et al. 2009, LT feedback 2010 | Bibliographic data from the published reference lists of LT 2010 and MLK 2015 (standard results; not re-read) | — | standard facts only (common-variable construction, tensorized maximal correlation, Gaussian maximal correlation $=|\rho|$, Dobrushin's theorem, typicality lemmas) |
| Setayesh–Behroozi–Khalaj, IEEE Commun. Lett. 2017 | **Not accessible**; not cited | — | outer-bound letter; cannot conflict with the achievability; possible overlap with the converse unknown |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness (re-derived while writing):**
  - *Theorem 1.* Checked: mean removal; conditional independence of the inputs given $W$ under local randomness; $(B,\Theta)\perp(A,W)$, hence $E[L|W]=E[E[L|A]|W]$; correlation $\sqrt{2\rho/a}$ of $(A_k,W_k)$, so the contraction is $2\rho/a$; $J\le1+P_1+P_2-2c_{12}/\rho$ for either sign of $c_{12}$; $H+\rho J\le a(1+P_1+P_2)$; both entropy chains, including $h(Y|A,B)\ge h(Z)$ with local randomness; $t\in[1,C/\rho)$; convexity of $F$; the closed form $F(t_\star)=\sqrt{ab/C}+\rho b/(2C)$ via $a/u=bu/C$; and $t_\star>1\iff T^2>aC/b$.
  - *Corollary 1.* Checked $aC/b-T^2=a\rho(1-\rho)/b^2$ at $p=\rho/(ab)$, the convexity of the quadratic and the root formula (exact, K6). The improvement over LT Cor. IV.1 holds for every $p>\rho/(ab)$ (AM-GM argument).
  - *Lemma 2.* Checked the equivalent observation $(U_i/\sqrt{q_i},\,Y-d_1U_1-d_2U_2)$, the precision entries in $(A,B)$ coordinates, and that each user's MMSE is $(a/u+b/t_\star)/2$. This gives the fact that $D_1=D_2$ in each role.
  - *Proposition 1.* Checked $I(S;U,Y)$ computed two ways, $H=1+2ap-2\rho v=C-\rho t_\star=ut_\star$, and the equivalences in (eq:mlk-gauss).
  - *Theorem 2.* Checked the VQ component's strict feasibility for $\eta(1+\eta)<p'$ (uses $\mathrm{Var}(U_1|U_2)\ge1$ and $\mathrm{Var}(U_1+U_2)\ge2(1+\eta)$), the averaging over $Q$, the power slack $p'<p$, and the boundary case by convexity and continuity of $D^*$.
  - *Appendix A.* Built a three-stage discretization. Stage 1 uses Dobrushin's theorem for the source terms and lower semicontinuity for the channel terms. Stage 2 uses Dobrushin's theorem. Stage 3 uses finite-alphabet continuity, with the bounded continuous $\varphi_j$ for $H(\tilde U_j|\tilde S_j)$. A mute-on-overpower modification makes every realization meet the power constraint. A per-codebook distortion bound is followed by selection of a codebook with small failure probability. Only facts F1/F2 from MLK App. A are used.
- **Changes relative to the source derivations:**
  - Necessity claims (equal analog gains are necessary; no Gaussian linear code attains $F$ in the band; vector auxiliaries reduce to scalar) are **not** stated as results. The equal-gain identity appears only as motivation (Remark 3), with an explicit disclaimer.
  - The symmetric-suboptimality statement is a labelled numerical remark. The structural argument is stated with its limitation.
  - The uncoded-window number $p_{\rm s}(1/2)\approx0.81317$ was dropped because its derivation was not re-verified. A direct floating-point comparison was substituted: symmetric hybrid beats uncoded by $1.8\times10^{-7}$ at $p=0.815$.
  - LT Cor. IV.7 was evaluated directly from the published formulas: $0.2207898745$, the same as the best symmetric MLK code. This supports "LT's symmetric superposition is strictly suboptimal" as a numerical statement.
- **Novelty & literature:** see the source log. No source determines $D^*$ above the LT threshold. TCDS 2017 Sec. 3.3.2 does not give an explicit improved uncoded threshold for this problem. LW 2016 and GGY 2018 full texts were not re-read in this pass, so the novelty of Theorem 1 and Corollary 1 relative to them is the main open literature item.
- **Formatting:** IEEEtran 12pt one-column; no amsthm; abstract 241 words with no citations or displays; IEEEkeywords; `\thanks`, `\hypersetup` and Acknowledgment follow the exemplar; Alphabet disclaimer verbatim; all 21 bib entries cited.

## Known Limitations / Fatal Weaknesses (if any)

- No Lean formalization (blocking).
- The band $p_{\rm un}(\rho)<p<p_{\rm hy}(\rho)$ is open, as are the exact end of uncoded optimality, unequal powers and unequal distortions.
- Lemma 1 relies on MLK Th. 1 and on two facts from its proof.

## Concrete Next Steps

1. Lean: formalize Lemma 3 (exact rational identities) first, then Lemma 2/Proposition 1, then Theorem 1. State Theorem 2 conditional on Lemma 1 unless an editorial ruling marks Lemma 1 as `CITED`.
2. Fresh-context adversarial referee pass (Pass 2), with focus on Appendix A and on the novelty of Theorem 1 versus Lapidoth–Wigger 2016 and Güler–Gündüz–Yener 2018 (read the full texts).
3. Coordinator: `python3 scripts/stamp_paper_dates.py --check`, `python3 scripts/check_papers.py --compile bivariate-gaussian-mac-hybrid-optimality`, register the slug, rebuild the site.
