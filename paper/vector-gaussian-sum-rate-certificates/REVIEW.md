---
paper: vector-gaussian-sum-rate-certificates
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: source-coding
review_rounds: 3
last_reviewed: 2026-12-13
verdict_summary: "Round-2 fresh-context referee: no mathematical error found in Theorems 1-2, Proposition 1 or Lemmas 1, 3-6 (line-by-line audit, exact-rational identities, independent end-to-end solves in which the Wang-Chen program at the constructed Z reproduces the Berger-Tung value); Lemma 2 was misattributed (per-code form and Appendix A proof are not Wang-Chen Th. 5, whose proof is a CEO-coupling limit) and is now restated as a black-box consequence of WC14 Def. 2/Th. 5; positioning against Rahman-Wagner quantified (Example 1 lies outside their settled portions, but only by 5e-5 nats). Note-level (N3/S3/E3); held at major-update for the Lean gate. Round 3: trimmed 19 -> 16 pp (15 pp content), RW margin stated in Sec. I, second Example-1 instance with margin ~0.0195 nats."
next_steps: "1. Lean 4 formalization of Lemmas 1, 3-6, Proposition 1, Theorems 1-2 under lean/InfoTheory/PaperProofs/ (Lemma 2 CITED: WC14 Th. 5 + Def. 2 comparison, proof paragraph now directly after the lemma). 2. Fresh-context check of the Round-3 trim (16 pp: main text to p. 13, appendices + acknowledgment to p. 15, references p. 16) and of the second instance of Example 1 (RW Lemma 6(a) margin ~0.0195 nats, code/rw_margin_second_instance.py). 3. Optional: IEEE text of Rahman-Wagner 2012 Sec. 6 (to confirm the Lemma 6(a) threshold model used in the margin scripts). 4. Coordinator kernel checks, stamp dates, register slug."
tags: [multiterminal-source-coding, berger-tung, vector-gaussian, covariance-distortion, sum-rate, dual-certificate, wang-chen-outer-bound]
---

# Peer Review & Editorial Ledger: `vector-gaussian-sum-rate-certificates`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). Blocking: Lean 4 formalization of all own numbered results (project decision: paper drafted first, Lean later) and a fresh-context Round-2 referee pass.
- **Preprint category:** `Note Preprint`. Contribution depth: a complete resolution of the sum rate in one explicitly open sub-case (vector–scalar, all of Wang–Chen's $\mathcal D_3$ and all couplings $b$ left partly open by Rahman–Wagner), plus a one-sided rank-one theorem. Sum rate only, not the region; the certificate route is shown (numerically) not to extend to full-rank $d=2$. This is a focused special-regime resolution, i.e. Note-level, not a Full Paper.
- **Round-2 fresh-context referee scores (supersede the drafter's):** Correctness 4/5 (Lean gate pending; no error found), Novelty 3/5, Significance 3/5, Exposition 3/5; type Note; status `major-update`. See Round 2 below.
- **Self-assessed 4-axis scores (drafter, Round 1):**
  - **Correctness & Rigor:** 4/5 as drafted (all proofs complete on paper and re-derived; 5/5 requires the Lean gate). One `[sketch]`-level item (trace version) and one sketched converse (general rank-one) are confined to labelled remarks.
  - **Originality & Technical Novelty:** 3/5 (first $\mathcal D_3$ sum-rate result without parameter restriction; method is Wang–Chen's bound plus an explicit, nontrivial dual with a full multiplier and a point-to-ellipsoid reduction).
  - **Significance & Scope:** 3/5 (settles the vector–scalar sum rate completely; rank-one is a measure-zero family for $d\ge2$; full region untouched).
  - **Clarity, Conciseness & Exposition:** 4/5 (roadmap in Section I, routine computations in appendices; 18 pages single-column including references and appendices; a tightening pass could target 15).
- **Standalone compliance:** zero repository leakage checked by `check_papers.py` patterns and manual read; no internal file or attempt names in `main.tex`/`references.bib`.
- **Build check:** `python3 scripts/check_papers.py --compile vector-gaussian-sum-rate-certificates` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- *Narrowness.* Only the sum rate, only $d_2=1$ in full generality; the motivating question (full region, $d_1=d_2=2$) is untouched, and Theorem 2 needs a one-sided hypothesis on a measure-zero family.
- *Method is not new in kind.* The converse is Wang–Chen's Theorem 5 verbatim; the contribution is the explicit dual. An AE could call this a computation inside a known framework.
- *Prior-art risk.* Rahman–Wagner (2012) §6 settle $b=0$ and parts of the boundary for $b\ne0$; if the sum-rate-optimal point always fell into their Lemma 6(a)/(c) portions, Theorem 1 would add little. Mitigation: Example 1 is a $\mathcal D_3$ instance with $b=2/5$ where both constraints bind (dropping $D_2$ lowers the sum rate from 1.36824 to 1.20397 nats); the paper claims only what RW prove and that Theorem 1 covers all cases, without asserting that every $b\ne0$ point is outside RW's portions.
- *Why it is overcome (drafter's view).* Wang–Chen (2013) state verbatim that the sum rate on $\mathcal D_3$ is open; Theorem 1 closes it for every vector–scalar instance with a short, elementary, checkable proof, and the "every KKT point is global" statement has algorithmic value. Note-level is the honest classification.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (existence of Gaussian minimizer; local minimizers are KKT points; $R_{\rm sum}\le R_{\rm BT}$) | Pending Lean 4 formalization (Lean queue) | `NONE` |
| Lemma 2 (Wang–Chen outer bound, weights (1,1); since Round 2 stated only as $2R_{\rm sum}\ge\Psi_Z(D+\varepsilon I)$) | Wang–Chen, IEEE T-IT 60(9) 2014, Def. 2 and Thm. 5 (published PDF), via the one-paragraph proof after the lemma (Round 3: the per-code sketch and the trace remark that used it were removed) | `CITED` |
| Proposition 1 (full-multiplier dual certificate ⇒ sum-rate tightness, with $\varepsilon$-slack) | Pending Lean 4 formalization | `NONE` |
| Lemma 3 (sandwich: (a) Gram condition ⇒ certificate; (b) $d_2=1$ lens) | Pending Lean 4 formalization | `NONE` |
| Lemma 4 ($\|c_1\|<1$) | Pending Lean 4 formalization | `NONE` |
| Lemma 5 (cubic identity; $\delta(\sigma)<1$) | Pending Lean 4 formalization (identity also checked in exact rationals: `code/key_identity.py`; this is corroboration, not a NUMERIC certificate of the lemma) | `NONE` |
| Lemma 6 (point-to-ellipsoid distance $\le\delta(\sigma)$) | Pending Lean 4 formalization | `NONE` |
| Theorem 1 (vector–scalar sum rate; every KKT point global) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (rank-one $\Sigma_{12}$, one-sided) | Pending Lean 4 formalization | `NONE` |
| Example 1 ($\mathcal D_3$ membership, both instances) | exact rational arithmetic in the text; floating-point illustration `code/example_d3.py`; RW positioning `code/referee2/rw_positioning.py` (first instance) and `code/rw_margin_second_instance.py` (second instance: exact $\mathcal D_3$ checks, exactly feasible rational BT point, 50-digit closed forms) | n/a (example, not a numbered result) |
| Remarks 1–5 (matching-condition comparison; sharpness + WTV recovery; latent variable; general rank-one conjecture; full-rank limits) | labelled remarks; numerical evidence from `code/` | n/a |

Counts: CITED 1, NUMERIC 0, NONE 8 (all own numbered results are in the Lean queue).

Note on numbering: LaTeX numbers lemmas in order of appearance: Lemma 1 (`lem:gauss`), Lemma 2 (`lem:wc`), Lemma 3 (`lem:sandwich`), Lemma 4 (`lem:c1`), Lemma 5 (`lem:cube`), Lemma 6 (`lem:dist`).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Wang–Chen (2014) | Published IEEE T-IT 60(9):5533–5552 PDF (author site; page headers carry volume/pages) | `https://www.ece.mcmaster.ca/~junchen/IT_vectorMT.pdf` | Def. 2 (operational definition, p. 5536), Sec. III-B Thm. 5 and Remark (log+ → log), Lemma 1 and the set $\mathbb D(D_1,\dots,D_L,\Sigma)$ (p. 5537–5538), Thms. 9–10 (high-resolution, weak dependence, non-explicit thresholds) |
| Wang–Chen (2013) | Published IEEE T-IT 59(6):3693–3708 PDF (author site) | `https://www.ece.mcmaster.ca/~junchen/Vector%20Gaussian%20Two-Terminal%20Source%20Coding_published.pdf` | p. 3701: domain $\mathcal D$, $\mathcal D_0$, Lemma 3; p. 3702: Thm. 9, $\mathcal D_1,\mathcal D_2,\mathcal D_3$, verbatim "The characterization of $R(D_1,D_2,1,1)$ for $(D_1,D_2)\in\mathcal D_3$ remains an open problem. It is worth noting that $\mathcal D_3=\emptyset$ in the scalar case", and the remark that the vector one-helper problem was solved (refs. to Rahman–Wagner) |
| Wang–Chen (2014), Round 2 | Published PDF (author site, journal pagination) | same | Def. 2 (exact $\preceq D_i$, no ε), Th. 5 (p. 5537), App. B proof via CEO coupling and $\beta\to\infty$ limit (pp. 5546–5547) |
| Rahman–Wagner (2012) | arXiv:1001.4739v1 (only arXiv version); journal abstract (IEEE T-IT 58(1):172–188, DOI 10.1109/TIT.2011.2170930) via catalog record | `https://arxiv.org/abs/1001.4739` | §6: Def. 4, normalization, Theorem 4 outer bound (54)–(64), Lemma 6(a)–(c): full region iff $b=0$ part (b), boundary portions for $b\ne0$. Journal abstract also says the general outer bound is "partially tight in general". Journal full text not accessible (non-blocking per §1.3). |
| Rahman–Wagner (2011) | Crossref metadata (Allerton 2011, pp. 1710–1717); arXiv:1112.6367 abstract via search | Crossref | Bibliographic data; that the vector one-helper region is determined |
| Wagner–Tavildar–Viswanath (2008) | Crossref metadata; scope as restated in WC14 Sec. I and WCW10 Sec. I | Crossref | Bibliographic data; scalar two-encoder region via CEO coupling |
| Wang–Chen–Wu (2010) | Published PDF, abstract and Sec. I | `https://www.ece.mcmaster.ca/~junchen/SumRateDSC_IT.pdf` | EPI-free sum-rate lower bound; scalar terminals |
| Yang–Zhang–Xiong (2013) | arXiv:1009.2077 (ar5iv) setup section; Crossref for journal data | `https://arxiv.org/abs/1009.2077` | Scalar terminals; two-terminal problems with 2×2 matrix distortion on scalar sources |
| Courtade–Weissman (2014) | Crossref metadata + catalog abstract | Crossref | Two-encoder log-loss region, finite alphabets, BT tight |
| Ekrem–Ulukus (2014) | Crossref metadata; WC14 Sec. I statement | Crossref | Outer bound for vector Gaussian CEO by a different method |
| Oohama (1997, 1998, 2005), Prabhakaran–Tse–Ramchandran (2004), Liu–Viswanath (2007), Berger (1978), Tung (1978) | Crossref metadata / standard bibliographic data | Crossref | Bibliographic data only; cited for background, not for specific theorem numbers |
| Boyd–Vandenberghe (2004) | Textbook | — | Sec. 5.9 (generalized inequalities, KKT under Slater) |

Novelty searches (2026-12-13): "vector Gaussian two-terminal source coding sum rate Berger-Tung tight covariance distortion constraints" (extended), plus the searches recorded in the underlying referee reports ("Gaussian two-terminal one vector one scalar source both distortion constraints", "Rahman Wagner scalar-help-vector follow-up"). No result settling the vector–scalar sum rate for $b\ne0$ or on all of $\mathcal D_3$ was found. A withdrawn arXiv paper (1904.05179) on a different scalar-help-vector setup is not cited.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness.** Re-derived every step while writing:
  - Lemma 1: existence via $f(B)\ge\log(1+\lambda_{\min}(\Sigma)\|B\|)$; local-min ⇒ linearized convex program ⇒ Slater ($B=\beta I$) ⇒ KKT; closure argument for singular $B$.
  - Proposition 1: $Z\succ0$, $A+Z^{-1}=G^{-1}-B$, $h_Z(E)=G$, value identity, Woodbury $(E+Z)^{-1}=P-PGP$, $Z(E+Z)^{-1}=GP$, stationarity in $Y$ and $H$, $M'B=0$ automatic, complementarity via $P(\Sigma-E)=B\Sigma$, and the $\varepsilon$-slack term $-\varepsilon\operatorname{tr}L$ (this replaces the continuity/limiting argument of the attempts and gives an exact certificate; referee repair (a′) of the vector–scalar referee applied).
  - Lemma 3(a): constructed $F$ with $F_{11}=CK^{-1}C^\top+\eta I$ so that $E-G=F\succ0$ strictly (exact certificate, no $\eta\to0$ limit); (b) explicit $K=s+q$.
  - Lemma 4: equality analysis.
  - Lemma 5: identity $(1-s+s^2\ell)(1-g_s)=(1-s)^2(1-s\ell)^3$ expanded by hand (Appendix C) and checked exactly (`code/key_identity.py`); $f_s=g_s-4s(1-s)\ell$. This direct form replaces the change of variable $y=(1+s)\ell$ and the "cube identity" of the attempts.
  - Lemma 6: Steps 0–3 and end points re-derived; the $\sigma=0$ and $m_2=0$ cases noted (referee repair (b)); the bound is stated as $\delta(\sigma)$, which the referee's adversarial search attains numerically (repair (c), Remark 2).
  - Theorem 2: re-derived $L_2$, $V=vf^\top$, $\Delta$, $\tau$ bound, the explicit $G$, the reduction to $s(1+(1-s)\ell_1)^2+s\tau^2<1$, the separate $\ell_1=0$ branch (referee repair (c) of the first referee) and the $\sigma=0$ case.
  - Minimal-$F$ generality (vector–scalar referee Claim 2 wording): not needed in the manuscript, which only uses the sufficient direction.
- **Repairs from the underlying referee reports applied.**
  - Full multiplier $M'$ (first referee, Claim 2) is the basis of Proposition 1.
  - Block-diagonal "obstruction" (attempt Claim 6) is not presented; the refuted inference is absent.
  - Counts: "29 of 65" $\mathcal D_3$ instances (not 26) — the manuscript does not quote this count.
  - Ill-conditioning of direct Wang–Chen evaluation is stated in Remark 7 (full-rank limits), and the manuscript does not claim a gap in the outer bound.
  - The scalar-latent (WTV) structure is addressed in Remark 4 (`rem:latent`).
- **Novelty & literature.** See the log above. Positioning table (Table I) lists WTV 2008, WC13 Thm 9, WC14 Thms 9–10, RW12 Lemma 6, and Theorems 1–2.
- **Standalone formatting.** IEEEtran 12pt onecolumn; no amsthm; abstract 244 words, no math displays or citations; IEEEkeywords; `\markboth` short title; `\thispagestyle{plain}`; `\thanks` and Acknowledgment follow the pattern of the source-coding papers held at `major-update` with Lean pending (`envelope-universal-redundancy`).
- **Numerical evidence in remarks only.** Example 1 numbers (`code/example_d3.py`, output `code/example_d3.out`); end-to-end counts 99/376 doubly singular, 34 with $B_2=0$ and active $D_2$ (`code/referee_vs_e2e.out`); sharpness values, Remark 2 (`code/referee_vs_abstract.out`, `code/key_identity.out`); general rank-one distances 0.9949/0.9942/0.9947 (`code/fullcert_stress.out`); full-rank failure slacks +0.0022 and +0.0147 (`code/referee_vs_fullrank.out`, also `code/fullcert_counterexample.out`).
- **Build:** `python3 scripts/check_papers.py --compile vector-gaussian-sum-rate-certificates` — 0 errors, 0 undefined references/citations, 0 overfull hboxes (2026-12-13); `python3 scripts/stamp_paper_dates.py --check` passes. PDF: 18 pages.

### Round 2 request list (from Round 1; answered below)

Requested focus:
1. Appendix B, Step 3: monotonicity of $A_+^2+B_+^2$ in $\ell_2$ on $[0,\bar\ell_2]$ and the end-point case split at $\ell_1=1/(1+s)$.
2. Proposition 1 with $\varepsilon$-slack and its interface with the operational definition ($D_k+\varepsilon I$ vs. Wang–Chen Def. 2).
3. Appendix A sketch of Wang–Chen Thm 5 (time averaging, $H\preceq h_Z(\tilde D)$, $H\succ0$).
4. Positioning against Rahman–Wagner Lemma 6(a),(c): is the claim in Section I and Table I fair?
5. Whether the general rank-one remark's sketched sufficiency and necessity are correctly stated.

### Round 2 — fresh-context referee (2026-12-13, independent agent; did not draft the paper)

**Scores (1–5).** Correctness & Rigor **4/5** (no error found in the main line; 5/5 is blocked only by the Lean gate: all own numbered results are `NONE`). Novelty **3/5**. Significance **3/5**. Exposition **3/5**. **Recommended type: Note.** **Status: `major-update`** (never `t-it-ready` before the Lean gate).

**Strongest Case for Rejection.** The converse is Wang–Chen's Theorem 5 applied verbatim, so the contribution is a hand-built dual point for a known convex bound in the narrow case $d_2=1$ (plus a one-sided rank-one case). Moreover, for $b\ne0$ the Rahman–Wagner portion settled by their Lemma 6(a), combined with the standard Gaussian scheme, already comes within $5\times10^{-5}$ nats of the sum rate in Example 1, and within $\le 8\times10^{-3}$ nats in every $\mathcal D_3$ instance we sampled. An AE could therefore call the result an exact-but-marginal closure of a small corner. *Why it is not fatal:* Wang–Chen (2013) state verbatim that the sum rate on $\mathcal D_3$ is open. Rahman–Wagner's own outer bound is loose there (1.2507 vs 1.36824 nats in Example 1). An exact converse is the standard of the field, and the full-multiplier certificate together with the point-to-ellipsoid reduction is a reusable, checkable device. The paper is Note-level, not Full-Paper-level.

**Drafter's flagged items.**
1. *Appendix B Step 3 (monotonicity).* Correct. $dA/d\ell_2=-\sigma+sy/(2x)+x/(2y)\ge0$ by AM–GM in the interior. On $\{\sigma x>y\}$ we have $x>y/\sigma\ge\sigma s y$, so $d(\sigma x-y)/d\ell_2>0$, and positivity cannot be lost as $\ell_2$ increases. $\sqrt{\ell_1/(1-s\ell_2)}$ is nondecreasing. The end-point split at $\ell_1=1/(1+s)$ and both end-point values were re-derived; the value $f_s(\ell_1)$ was also checked exactly (`code/referee2/ident.py`). Steps 0–2 and cases (i)–(iii) were checked as well, including the $\alpha=0$, $m_2=0$, $d_1=1$ and $\sigma=0$ edge cases. Adversarial search (3000 Nelder–Mead runs over normalized KKT data, $d_1\le4$) found $\max[\dist(2C,\mathcal V)-\delta(\sigma)]=0$ (`adv_dist.py`).
2. *ε-slack vs Wang–Chen Def. 2 / Th. 5.* We read the published WC14 (author PDF with journal pagination, pp. 5536–5537, App. B pp. 5546–5547).
   - Def. 2 requires $\Sigma_{X_i^n|W}\preceq D_i$ exactly for all large $n$, with no ε.
   - Th. 5 bounds the operational $R(D_1,\dots,D_L,\alpha)$ for $D_i\succ0$.
   - The **per-code** form in the old Lemma 2 is *not* the statement of Th. 5. Also, WC14 prove Th. 5 by coupling with a CEO problem and taking a limit $\beta\to\infty$, not by the direct argument in old Appendix A, so "We follow [WC14]" was a misattribution.
   - **Fixed:** Lemma 2 now states only $2R_{\rm sum}(D)\ge\Psi_Z(D+\varepsilon I)$. A paragraph derives it from Def. 2 and Th. 5 as a black box: achievable in our sense ⇒ achievable in WC's sense at $D+\varepsilon I$; weights (1,1) remove the $\log^+$ terms; WC's feasible set ⊆ ours (extra $\Gamma_k\preceq\Sigma_{Z_k}$, and $(D^{-1}+\Sigma_Z^{-1})^{-1}=h_Z$). Proposition 1 uses only this form.
   - Appendix A is retitled as a direct per-code argument that differs from WC's proof. It is labelled a sketch and used only in the trace remark. We checked it step by step: conditional independence given $Y^n$, the max-entropy bounds, block-diagonality of $H$, and $H_t\preceq h_Z(D_t)$ by LMMSE from $(\hat X_t,Y_t)$ plus concavity. It is sound at sketch level.
3. *Lemma 2 / Appendix A: faithful restatement or full proof?* After the fix, Lemma 2 is a faithful black-box consequence (`CITED`), and no full proof is needed for the main results.
4. *Positioning vs Rahman–Wagner Lemma 6(a),(c)* (arXiv:1001.4739v1 §6, read in full: Def. 4, Th. 4 (54)–(64), Lemma 6, $R_1^*$).
   - The Section I and Table I wording ("parts of the boundary if $b\ne0$") is fair.
   - However, Example 1 did not show that RW fail to settle it. We computed:
     - Lemma 6(c) is vacuous for Example 1: $\bar D-\bar D^*=0$ and $b\ne0$, so $R_1^*=\infty$.
     - Lemma 6(a) needs helper rate $\ge R_2^*\approx0.271465$, while the BT optimum uses $I(X_2;U_2)\approx0.271343$. At that rate the one-helper optimum gives $X_2$-distortion $0.500104>1/2$ (tight-tolerance check).
     - So the sum-rate face lies outside the settled portions. The best sum rate in portion (a) is $1.368290$ vs $R_{\rm BT}=1.368240$.
     - RW Th. 4 gives only $\approx1.2507$.
   - **Added** these numbers to Example 1 with an honest "small margin" sentence (`code/referee2/rw_positioning.py`, `.out`).
   - A scan of 12 random $\mathcal D_3$ instances (`d1=2`, all $b\ne0$) gave margins from $5\times10^{-7}$ to $8\times10^{-3}$ nats. The smallest may be zero, meaning RW already settle those instances. The paper must not, and now does not, imply otherwise.
5. *Remark 6 (general rank-one).*
   - The sufficiency sketch holds numerically: 0 failures in 1500 near-boundary trials for rank-one $C$ with $d_2\in\{2,3\}$, versus 32/300 failures for full-rank $2\times2$ $C$ (`rem6.py`).
   - The necessity statement was correct but under-argued. **Fixed:** any certificate satisfies Lemma 3(a)'s hypothesis with $K=I-G_2$ (Schur complements), which forces $\|Y\|<1$ and $\|Y-2C\|<1$, so $\dist<1$ (strict).

**Line-by-line audit (all re-derived).**
- Lemma 1: existence bound, concavity ⇒ linearization, Slater point, generalized KKT.
- Proposition 1: $Z\succ0$, $A+Z^{-1}=G^{-1}-B$, $h_Z(E)=G$, value identity, Woodbury, adjoint of $Dh_Z$, (statY), (statH), $M'B=0$ via $M_1^{1/2}RM_2^{1/2}$, complementarity, and the four-term bound with $-\varepsilon\operatorname{tr}L$.
- Normalized coordinates: invariance; $M'\leftrightarrow Y\in\mathcal V$.
- Lemma 3: (a) Schur complements and the strict η; (b) $K=s+q$.
- Lemma 4: equality case via $L(I-J^2)q=0$.
- Lemma 5: exact.
- Theorem 1: θ-interpolation.
- Theorem 2:
  - rank of $E_{12}$;
  - $L_2=I-s\ell_1ff^\top$;
  - $L_1\Delta^{-1}L_1\preceq L_1$ ⇒ $\ell_1\le1/(1+s)$ and $s\tau^2\le\psi_s$;
  - the explicit $G$;
  - Schur reduction to $s(1+(1-s)\ell_1)^2+s\tau^2<1$, with $u=\sigma|v_1|$ checked;
  - the $\ell_1=0$ and $\sigma=0$ branches.
- Remark 4: the latent-variable construction is correct.
- Example 1: exact arithmetic re-done ($\phi_1=3/4$, $\det(\phi_2-D_1)=-7/200$, eigenvalues 1/10 and 9/10). The membership in $\mathcal D_3$ matches WC13's definitions on p. 3701–3702 (sets $\mathcal D,\mathcal D_0,\mathcal D_1,\mathcal D_2,\mathcal D_3$, and the verbatim "remains an open problem").
- **Minor wording fix:** the remark after Prop. 1 said the full multiplier "matters exactly when" both $B_k$ are singular; this is now "can matter only when".
- Remark 2: $\delta(\sigma)=\sigma$ holds up to $\sigma\approx1/\sqrt2$ ($\partial_\ell f_s(0)=s(2s-1)$), consistent with "for $\sigma\le0.7$".

**Independent numerics (`code/referee2/`).**
- Own DCA solver, KKT multipliers by SDP, the paper's certificate construction, then an independent conic solve of the Wang–Chen program at the constructed $Z$.
- Example 1: $\Psi_Z=f(B)=2.736480$, so $R_{\rm BT}=1.368240$ is confirmed.
- 14 $\mathcal D_3$ vector–scalar instances ($d_1\in\{2,3,4\}$): all certified, $|f(B)-\Psi_Z|\le8.3\times10^{-6}$.
- 12 mixed-regime instances: all certified.
- 10 rank-one instances with $d_2\ge2$ (Theorem 2 explicit $G$): all certified with positive margin.

**Literature (2010–2026).** Searches: "vector Gaussian two-terminal source coding sum rate covariance distortion one scalar source Berger-Tung tight" (extended) and "vector Gaussian multiterminal … Rahman Wagner general source-coding problem both distortion constraints". No prior or concurrent result settles the vector–scalar sum rate on $\mathcal D_3$. Chen–Sun–Xu, arXiv:2612.09050 (Dec. 2026), treats finite alphabets at low distortion and does not overlap. Zahedi et al., arXiv:1504.01090, also does not overlap.

**Formatting / leakage.**
- No leakage; no amsthm or `\tableofcontents`.
- Abstract: 244 words, no math displays or citations.
- All 18 bib entries cited; IEEE abbreviations fine.
- `check_papers.py --compile`: 0 errors / 0 undefined / 0 overfull after the edits.
- **Length:** now 19 pp (17 pp of content plus 2 pp of references) against the ~15 pp Note guideline. Trimming is a blocking exposition item: condense the trace remark, Remarks 6–7, the experiments paragraph and the "Verification" paragraph.

**Remaining blockers.**
1. Lean gate (all own results `NONE`).
2. Length trim.
3. (Recommended) Quote the RW margin in Section I and consider an example with a larger margin.
4. Coordinator checks.

## Known Limitations / Fatal Weaknesses (if any)

- Sum rate only; full region open. Rank-one theorem one-sided. Full-rank $d=2$: attained certificates fail numerically (not a proof of a gap).
- No Lean formalization yet (blocking for validation).
- Margin over Rahman–Wagner Lemma 6(a) is small: $5\times10^{-5}$ nats in the first instance of Example 1 and $\approx0.0195$ nats (2.7% of the sum rate) in the second; some $b\ne0$ instances may already be settled by RW. The Lemma 6(a) threshold is modelled as in the Round-2 referee's script (arXiv v1 reading); the margin scripts inherit that reading.
- Rahman–Wagner journal text not read (abstract consistent with arXiv v1); non-blocking per §1.3.
- An in-house weighted-sum result (uniform bound for largest canonical correlation $\le1/2$) exists in the working notes but is not included in the manuscript; it could be added as a corollary on weighted sums if formalized.

## Concrete Next Steps

1. Fresh-context Round-2 referee on `main.tex` (focus list above).
2. Lean 4: `lean/InfoTheory/PaperProofs/VectorGaussianSumRate.lean` covering Lemmas 1, 3–6, Proposition 1, Theorems 1–2 (Lemma 2 as a cited hypothesis or proved if the Bridge toolkit permits).
3. Coordinator re-verification of every Lean module (`lake build`, kernel replay, axiom guard) before validation; then `stamp_paper_dates.py --compile`, `check_papers.py --compile`, register slug.

### Round 3 — revision (2026-12-13, revision agent, Pass 3)

Addresses the Round-2 non-Lean blockers (2) length and (3) Rahman–Wagner positioning. No proof step of a numbered result was removed or weakened; Lemmas 1–6, Proposition 1 and Theorems 1–2 keep their full arguments (Appendix B and C unchanged apart from wording).

- **Length: 19 pp → 16 pp** (`pdfinfo`), i.e. 17 pp of content → 15 pp (main text ends p. 13; Appendices A–B and the acknowledgment end p. 15; references p. 16). Changes:
  - Abstract 244 → 202 words (dropped the list of special regimes).
  - Section I: condensed the background paragraphs, the contributions bullets, and merged "Barrier", "Sharpness and limitations" and "Organization" into one paragraph.
  - Section II: merged the Notation/Model subsections; "Wang–Chen regimes" is a run-in paragraph; $R_{\rm sum}$ display inlined; Lemma 1 proof tightened (same steps).
  - Lemma 2: the Def. 2 / Th. 5 comparison is now the lemma's proof (same content, verbatim logic).
  - **Removed** the trace-constraint remark and the per-code sketch of Lemma 2 (old App. A) that only it used. Both were sketches outside the numbered results; the conclusion now lists trace constraints as open (needing a per-code form of Lemma 2).
  - Merged the sharpness and WTV-recovery remarks; shortened the latent-variable, general rank-one and full-rank remarks (all numbers and the proved necessity direction kept); merged the experiments and "Verification" paragraphs into one; shortened the Lemma 6 proof outline and the conclusion.
- **Rahman–Wagner margin in Section I.** New paragraph "Margin over Rahman–Wagner" states that for $b\ne0$ the gain is mainly the exact converse: margins $\approx5\times10^{-5}$ and $\approx0.0195$ nats over the portions settled by RW Lemma 6, while RW's own outer bound is $\approx0.12$ nats low in the first instance; it also states that some $b\ne0$ instances may be settled by RW.
- **Second instance added to Example 1.** $\rho^2=19/20$, $D_1=\begin{pmatrix}1/2&3/10\\3/10&4/5\end{pmatrix}$, $D_2=2/5$ ($b=3/10$). Found by a floating-point scan over rational data (ρ² ∈ {4/5, 9/10, 19/20, 49/50}, $b\ne0$, exact $\mathcal D_3$ filter; largest margin found 0.0267 at ρ²=49/50; the chosen instance has simpler data). `code/rw_margin_second_instance.py` (output `.out`, runs in ~2 s):
  - exact: $0\prec D_1\preceq I$, $\phi_1(D_1)=21/40>D_2$, $\det(\phi_2(D_2)-D_1)=-13/125<0$, RW Lemma 6(c) vacuous ($(2,2)$ entry ≤ 1, $b\ne0$); all re-derived by hand.
  - $R_{\rm BT}$: per-helper-precision convex inner problem + golden section gives 0.719361006; DCA on the full program (as in `example_d3.py`) gives 0.719361006 (spread 5e-10); a rationalised, slightly shrunk point is checked **exactly** feasible and gives the certified upper bound $R_{\rm BT}\le0.7193610073$. Both constraints bind (0.5856 and 0.4581 without one of them). $B_2\approx0.709>0$.
  - RW Lemma 6(a) portion: one-helper optimum in closed form (Hadamard: unique max-det matrix below $S_{11}(r)$ and $D_1$ is $S^{1/2}U\min(\Lambda,I)U^\top S^{1/2}$), 50-digit `decimal` arithmetic: $R_2^*\approx0.344688$, least sum rate on the portion $0.7388983$, grid lower bound using monotonicity of $R_1(r)$: $0.7388611$. Margin ≥ 0.01950 (point estimate 0.019537). Not certified: that the one-helper optimum violates $D_2$ for every $r<R_2^*$ (grid of step $10^{-4}$ + bisection). The same model reproduces the first instance's Round-2 numbers ($R_2^*=0.271465$, 1.368291 vs 1.368240).
  - Stated in the text as a numerical illustration ("closed forms evaluated in 50-digit arithmetic"); no theorem depends on it.
- **Equations touched** (re-verified): inlined displays in Thm. 1, Lemma 6 and the model; Lemma 2 proof text moved, not changed; Example 1 numbers ($\Rsum\ge1.2507$ is the rounded-down 1.25073; 0.27146, 0.27134, 1.36829 from `rw_positioning.out`); second instance as above; 0.0195/0.71936 = 2.7%; 1.36824 − 1.25073 ≈ 0.12.
- **Build:** `python3 scripts/check_papers.py --compile vector-gaussian-sum-rate-certificates` — 0 errors, 0 undefined references/citations, 0 overfull hboxes (only the pre-existing underfull URL lines in `\thanks`); `python3 scripts/stamp_paper_dates.py --check` exit 0. All 18 bib entries still cited; no repository leakage (grep for Lean/repository/catalog/attempt/InfoTheory: only the `\thanks` and acknowledgment Lean-pending notes).
- **Not done:** Lean gate (blocker 1, out of scope for this pass); a fresh-context referee should re-read the trimmed text.

