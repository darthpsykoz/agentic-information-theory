---
paper: vector-gaussian-sum-rate-certificates
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: source-coding
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass-0/1 draft of a Note proving Gaussian Berger-Tung sum-rate optimality for vector-scalar Gaussian two-terminal sources under covariance constraints for all (Sigma, D1, D2), including the Wang-Chen regime D3 left open (Theorem 1), and for rank-one cross-covariance under a one-sided nonsingularity condition (Theorem 2), via explicit dual certificates for the Wang-Chen 2014 Thm 5 outer bound; proofs re-derived line by line by the drafter and by two earlier independent referee passes on the underlying attempts; held at major-update pending Lean 4 formalization and a fresh-context referee pass on the manuscript."
next_steps: "1. Fresh-context adversarial referee pass on main.tex (Round 2). 2. Lean 4 formalization of Lemmas 1 and 3-6, Proposition 1 and Theorems 1-2 under lean/InfoTheory/PaperProofs/ (Lemma 2 cited from Wang-Chen 2014). 3. Optional: obtain the IEEE journal text of Rahman-Wagner 2012 Sec. 6 to confirm Lemma 6 is unchanged from arXiv v1. 4. Then coordinator kernel checks, stamp dates, register slug."
tags: [multiterminal-source-coding, berger-tung, vector-gaussian, covariance-distortion, sum-rate, dual-certificate, wang-chen-outer-bound]
---

# Peer Review & Editorial Ledger: `vector-gaussian-sum-rate-certificates`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). Blocking: Lean 4 formalization of all own numbered results (project decision: paper drafted first, Lean later) and a fresh-context Round-2 referee pass.
- **Preprint category:** `Note Preprint`. Contribution depth: a complete resolution of the sum rate in one explicitly open sub-case (vector–scalar, all of Wang–Chen's $\mathcal D_3$ and all couplings $b$ left partly open by Rahman–Wagner), plus a one-sided rank-one theorem. Sum rate only, not the region; the certificate route is shown (numerically) not to extend to full-rank $d=2$. This is a focused special-regime resolution, i.e. Note-level, not a Full Paper.
- **Self-assessed 4-axis scores (drafter, to be re-scored by the fresh referee):**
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
| Lemma 2 (Wang–Chen outer bound, weights (1,1)) | Wang–Chen, IEEE T-IT 60(9) 2014, Thm. 5 (published PDF) | `CITED` |
| Proposition 1 (full-multiplier dual certificate ⇒ sum-rate tightness, with $\varepsilon$-slack) | Pending Lean 4 formalization | `NONE` |
| Lemma 3 (sandwich: (a) Gram condition ⇒ certificate; (b) $d_2=1$ lens) | Pending Lean 4 formalization | `NONE` |
| Lemma 4 ($\|c_1\|<1$) | Pending Lean 4 formalization | `NONE` |
| Lemma 5 (cubic identity; $\delta(\sigma)<1$) | Pending Lean 4 formalization (identity also checked in exact rationals: `code/key_identity.py`; this is corroboration, not a NUMERIC certificate of the lemma) | `NONE` |
| Lemma 6 (point-to-ellipsoid distance $\le\delta(\sigma)$) | Pending Lean 4 formalization | `NONE` |
| Theorem 1 (vector–scalar sum rate; every KKT point global) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (rank-one $\Sigma_{12}$, one-sided) | Pending Lean 4 formalization | `NONE` |
| Example 1 ($\mathcal D_3$ membership) | exact rational arithmetic in the text; floating-point illustration `code/example_d3.py` | n/a (example, not a numbered result) |
| Remarks 1–7 (matching-condition comparison, sharpness, WTV recovery, latent variable, trace version, general rank-one conjecture, full-rank limits) | labelled remarks; numerical evidence from `code/` | n/a |

Counts: CITED 1, NUMERIC 0, NONE 8 (all own numbered results are in the Lean queue).

Note on numbering: LaTeX numbers lemmas in order of appearance: Lemma 1 (`lem:gauss`), Lemma 2 (`lem:wc`), Lemma 3 (`lem:sandwich`), Lemma 4 (`lem:c1`), Lemma 5 (`lem:cube`), Lemma 6 (`lem:dist`).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Wang–Chen (2014) | Published IEEE T-IT 60(9):5533–5552 PDF (author site; page headers carry volume/pages) | `https://www.ece.mcmaster.ca/~junchen/IT_vectorMT.pdf` | Def. 2 (operational definition, p. 5536), Sec. III-B Thm. 5 and Remark (log+ → log), Lemma 1 and the set $\mathbb D(D_1,\dots,D_L,\Sigma)$ (p. 5537–5538), Thms. 9–10 (high-resolution, weak dependence, non-explicit thresholds) |
| Wang–Chen (2013) | Published IEEE T-IT 59(6):3693–3708 PDF (author site) | `https://www.ece.mcmaster.ca/~junchen/Vector%20Gaussian%20Two-Terminal%20Source%20Coding_published.pdf` | p. 3701: domain $\mathcal D$, $\mathcal D_0$, Lemma 3; p. 3702: Thm. 9, $\mathcal D_1,\mathcal D_2,\mathcal D_3$, verbatim "The characterization of $R(D_1,D_2,1,1)$ for $(D_1,D_2)\in\mathcal D_3$ remains an open problem. It is worth noting that $\mathcal D_3=\emptyset$ in the scalar case", and the remark that the vector one-helper problem was solved (refs. to Rahman–Wagner) |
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

### Round 2 (pending, independent fresh-context referee)

Requested focus:
1. Appendix B, Step 3: monotonicity of $A_+^2+B_+^2$ in $\ell_2$ on $[0,\bar\ell_2]$ and the end-point case split at $\ell_1=1/(1+s)$.
2. Proposition 1 with $\varepsilon$-slack and its interface with the operational definition ($D_k+\varepsilon I$ vs. Wang–Chen Def. 2).
3. Appendix A sketch of Wang–Chen Thm 5 (time averaging, $H\preceq h_Z(\tilde D)$, $H\succ0$).
4. Positioning against Rahman–Wagner Lemma 6(a),(c): is the claim in Section I and Table I fair?
5. Whether the general rank-one remark's sketched sufficiency and necessity are correctly stated.

## Known Limitations / Fatal Weaknesses (if any)

- Sum rate only; full region open. Rank-one theorem one-sided. Full-rank $d=2$: attained certificates fail numerically (not a proof of a gap).
- No Lean formalization yet (blocking for validation).
- Rahman–Wagner journal text not read (abstract consistent with arXiv v1); non-blocking per §1.3.
- An in-house weighted-sum result (uniform bound for largest canonical correlation $\le1/2$) exists in the working notes but is not included in the manuscript; it could be added as a corollary on weighted sums if formalized.

## Concrete Next Steps

1. Fresh-context Round-2 referee on `main.tex` (focus list above).
2. Lean 4: `lean/InfoTheory/PaperProofs/VectorGaussianSumRate.lean` covering Lemmas 1, 3–6, Proposition 1, Theorems 1–2 (Lemma 2 as a cited hypothesis or proved if the Bridge toolkit permits).
3. Coordinator re-verification of every Lean module (`lake build`, kernel replay, axiom guard) before validation; then `stamp_paper_dates.py --compile`, `check_papers.py --compile`, register slug.
