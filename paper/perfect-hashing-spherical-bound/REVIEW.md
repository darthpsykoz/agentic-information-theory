---
paper: perfect-hashing-spherical-bound
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: coding-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Note candidate, drafting pass only (Pass 0/1). New unconditional upper bound R_k <= rho_k for every k >= 4 (weighted Hansel distance + Hessian/Garding/AM-GM Euclidean embedding + Kabatiansky-Levenshtein); certified improvements over the best published values for k = 4, 5, 7, 8 and 9-13 (0.19%-7.1%), no improvement for k = 6. Every proof step re-derived while drafting; certified numerics re-run. Held at major-update: the analytic lemmas and Theorem 1 have no Lean backing (verdict NONE), and no fresh-context referee has yet reviewed the manuscript."
next_steps: "(1) BLOCKING: Lean 4 formalization of Lemmas 2-5 and Theorem 1 in a PaperProofs module (Garding concavity, Schoenberg, Maclaurin and Kabatiansky-Levenshtein may enter as explicit cited hypotheses), or an explicit editorial ruling on Lean coverage. (2) BLOCKING: fresh-context adversarial referee pass (Pass 2) on main.tex. (3) Non-blocking source checks: DGR journal/accepted manuscript for 0.31477 vs 0.31478 (k = 4 row; full text 403 this session); first-hand reading of Garding 1959 and Renegar 2006 for the hyperbolicity facts in Lemma 4 Step 1 (confirmed here only via secondary restatements). (4) Coordinator: decide whether to cite the author's own earlier k = 4 preprint (0.309011), which the k = 4 row of Table I supersedes; register slug, stamp_paper_dates --check, check_papers --compile, rebuild site."
tags: [perfect-hashing, k-hash-codes, zero-error-list-decoding, hansel-lemma, spherical-codes, kabatiansky-levenshtein, hyperbolic-polynomials, certified-computation]
---

# Peer Review & Editorial Ledger: `perfect-hashing-spherical-bound`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after the drafting pass (Pass 0/1) only.
- **Preprint category:** `Note Preprint`. One focused theorem (a new upper bound on $R_k$ for every $k\ge4$), one reusable lemma (the embedding lemma, sharp at the uniform distribution) and a certified table. It does not change the order of $R_k$, does not improve $k=6$, and the numerical gains are 0.2–7%. That is the depth of a Note, not a Full Paper.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every step re-derived during drafting (log below); certified computation re-run. It cannot be `5/5` under §1.6 while Lemmas 2–5 and Theorem 1 have no Lean backing.
  - **Originality & Technical Novelty:** `4/5`. Spherical codes / the Kabatiansky–Levenshtein bound have not, to our knowledge, been used for perfect hashing. The Hessian identity for the anchor-averaged Hansel weight and the all-distribution Euclidean embedding (Gårding concavity + an exact AM–GM identity, with equality and optimality at uniform) are new as far as the searches below show. Not new: anchor averaging with a fixed pair, plus a minimum-distance bound near uniform frequencies (Della Fiore–Costa–Dalai 2022, §5), and Hansel + minimum distance for $k=4$ (Dalai–Guruswami–Radhakrishnan 2020); both are credited in Section I and after Lemma 3.
  - **Significance & Scope:** `3/5`. First improvements since 2022 of the published $k=5,7,8$ values and of the $k=9..13$ values; one unconditional method covering every $k\ge4$; clean conceptual statement (FK = Plotkin bound of the embedded code, Remark 1). Against: small gains, $k=6$ untouched, order gap untouched.
  - **Clarity, Conciseness & Exposition:** `4/5`. Roadmap and barrier in Section I, short lemma proofs, routine identity and certification mechanics in the appendices; 14 pages single-column.
- **Standalone compliance:** no repository paths, agent names, internal problem identifiers or internal file names in `main.tex` / `references.bib`; the code is referred to only as "the supplementary code". `check_papers.py` passes (below).
- **Build check:** `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes (Round 1 record).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Incrementality.** The gains are 1.5% ($k=5$), 0.19% ($k=7$), 1.05% ($k=8$), 0.2–1.6% ($k=9..13$), and nothing at $k=6$. The relative gain over Fredman–Komlós decays like $e^{-k/2}$, so the method says nothing about the order of $R_k$, which is the actual open question. A strict editor could call this a constant-level refinement.
2. **Prior-art overlap.** Hansel-plus-minimum-distance was already used by DGR ($k=4$) and DFCD §5 ($k\ge5$, with exactly the averaging over $k-4$ anchors used in Lemma 3). The KL bound is the standard "next step" after Hamming-distance LP bounds. A referee could call the embedding lemma "a clever but routine use of concavity of $e_m^{1/m}$".
3. **Why the objections are (in our view) not fatal for a Note.** (i) The prior minimum-distance arguments were qualitative only for $k\ge5$ (DFCD §5 gives no numbers) because Hamming distance ignores symbol identities; the embedding lemma is precisely what makes the step quantitative and case-split free, and it is sharp at uniform. (ii) It gives the first explicit improvement of the DFCD $k=5,7,8$ values and of all tabulated $k=9..13$ values, with a single unconditional method. (iii) Remark 1 gives a clean structural explanation of the Fredman–Komlós bound (Plotkin bound of an explicit Euclidean embedding), which is likely reusable. The objection that remains valid is significance, scored 3/5 accordingly.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (Kabatiansky–Levenshtein, as in Cohn–Zhao Eq. (2.6)) | literature | `CITED` |
| Lemma 2 (pair weight = $(k-3)!\,\partial_a\partial_b e_{k-1}$) | none; sympy exact check $k=4..8$ (`code/verify_embedding_lemma.py`, `code/independent_checks.py` (A)) | `NONE` |
| Lemma 3 (weighted Hansel distance) | none; numerical sanity test on 17 explicit perfect 4-/5-hash codes (`code/independent_checks.py` (E)) | `NONE` |
| Lemma 4 (embedding lemma) | none; uses cited Gårding concavity, Schoenberg, Maclaurin; cost identity (12) sympy-exact $k=4..7$ ((B)); inequality (11) 40-digit check ((D)); construction checked numerically $k=4..10$ | `NONE` |
| Lemma 5 (AM–GM identity) | none; sympy exact $n=3..8$ ((C)) | `NONE` |
| Theorem 1 ($R_k\le\rho_k$) | none | `NONE` |
| Proposition 1 (certified brackets, Tables I–II, comparisons) | `code/certify_bounds.py` (mpmath.iv 256-bit, exact rationals, two forms of $K$); cross-check `code/independent_checks.py` (F) | `NUMERIC` |
| Section VI: $P=2815/46656$ and $R_6>0.0044890959$ (unnumbered remark; relies on cited Xing–Yuan Lemma 2.3) | `code/certify_bounds.py` (3); cross-check (G) | `NUMERIC` (+ `CITED`) |
| Remark 1 (Plotkin recovers FK) | elementary, proof in text; unnumbered-result status (remark) | remark |
| Remark 2 (asymptotics) | labelled "not formally verified"; floating-point values only | remark |

The formal-verification paragraph in Section VI and the Acknowledgment state exactly this scope: numerics certified, analytic results proved in the text but not formalized in Lean 4.

**Reproduction.** From `paper/perfect-hashing-spherical-bound/code/` with Python 3 and mpmath 1.3, sympy 1.14, numpy 2.5:
```
python3 certify_bounds.py          > certify_bounds.out.txt          # ~3 s, ends "ALL CERTIFIED"
python3 verify_embedding_lemma.py  > verify_embedding_lemma.out.txt  # ~6 s
python3 independent_checks.py      > independent_checks.out.txt      # ~10 s, ends "ALL REFEREE CHECKS PASSED"
```
All three were run for this round (outputs committed alongside).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Della Fiore–Costa–Dalai, IEEE T-IT 68(8) 2022 | arXiv:2012.00620**v3** (22 Mar 2022, accepted version) | https://arxiv.org/abs/2012.00620v3 | Table 1 ("rounded upwards"; trailing digits 1/2 are footnote marks, so values are 0.16894, 0.08475, 0.04090, 0.01889); Table 3 (GR column for $k=9..13$); §2 Lemma 2 and proof (prefix partition); Remark 5 ($k=6$ limited by balanced subcodes); §5 (fixed pair at minimum distance + $k-4$ random anchors, near-uniform only, no numbers; Table 4 $U(b,k)$). |
| Della Fiore–Costa–Dalai, ISIT 2021 | arXiv:2101.10916v1 | https://arxiv.org/abs/2101.10916 | Table II lists 0.16894, 0.08475, 0.04090, 0.01889 (confirms the footnote-mark reading). Pages 256–261 from DBLP. |
| Guruswami–Riazanov, JCTA 188 (2022) | arXiv:1805.04151v1 | https://arxiv.org/abs/1805.04151 | Abstract; Theorem 1 ($\beta_5=0.190825$, $\beta_6=0.0922787$; effective for larger $k$ only modulo a conjecture). Journal bibliographic data from OpenAlex. |
| Costa–Dalai, DAM 289 (2021) | arXiv:2002.11025v1 | https://arxiv.org/abs/2002.11025 | Abstract (proves GR conjecture); Theorem 1 ($R_5\le0.1697$, $R_6\le0.0875$). |
| Cohn–Zhao, Duke Math. J. 163 (2014) | arXiv:1212.5966v2 | https://arxiv.org/abs/1212.5966 | Eq. (2.6) (KL bound on $A(n,\theta)$, $0<\theta<\pi/2$, asymptotic "$\lesssim$", citing KL78 Theorem 4); definition of $A(n,\theta)$. |
| Kabatiansky–Levenshtein, Probl. Inf. Transm. 14(1) 1978 | not read first-hand; statement via Cohn–Zhao (2.6) | — | Theorem 4 as restated by Cohn–Zhao (permitted route 6). |
| Xing–Yuan, Combinatorica 43 (2023) | arXiv:1908.08792 | https://arxiv.org/abs/1908.08792 | Lemma 2.3 (concatenation bound), Theorem 5.3 ($R_6\ge0.004488$). Journal data from OpenAlex. |
| Li–Shi, preprint | arXiv:2611.08230v1 (5 Nov 2026) | https://arxiv.org/abs/2611.08230 | Eq. (11) (code $C(q,s,d)$), Lemma 2.2 (restatement of XY Lemma 2.3); abstract (beats $B_q$ for every $q\ge3$). |
| Dalai–Guruswami–Radhakrishnan, IEEE T-IT 66(2) 2020 | abstract only (via OpenAlex/secondary); author copy at iris.unibs.it returned HTTP 403 | https://doi.org/10.1109/TIT.2019.2933424 | $6/19$ and 0.31477 from the abstract. An earlier internal reading of the accepted manuscript reported Theorem 6 = 0.31478 (rounded up). Either value is far above 0.2925154; the $k=4$ row is unaffected. Non-blocking. |
| Fredman–Komlós 1984; Körner 1986; Körner–Marton 1988; Arıkan 1994; Elias 1988; Hansel 1964; Nilli 1994 | not read first-hand (paywalled) | — | Used only for classical statements ($\FK_k$, random coding, Hansel covering, Arıkan's 0.3512 for $k=4$), all restated in DFCD §§1–2 and GR §1. Lemma 3 is proved in full in the paper, so no step depends on these texts. |
| Gårding 1959; Renegar 2006 | not read first-hand | — | Concavity of $p^{1/m}$ on the hyperbolicity cone and the cone = connected component of $\{p\neq0\}$ containing $e$: confirmed via secondary restatements (Bauschke–Güler–Lewis–Sendov, Canad. J. Math. 2001; Harvey–Lawson arXiv:0912.5220) found by web search. Real-rootedness of $e_m(z+t\mathbf 1)$ is proved in the text. Recommended non-blocking check. |
| Schoenberg 1935 | not read first-hand | — | Classical criterion for squared Euclidean distance matrices (conditionally negative semidefinite with zero diagonal); bibliographic data from OpenAlex. |

**Novelty searches (this round and the two underlying working notes).** arXiv API ("k-hashing", "perfect hashing", by date through Dec 2026), web searches for 2023–2026 upper bounds on $R_5,R_6$, for "spherical code"/"Kabatiansky–Levenshtein"/"weighted distance" + perfect hashing / 4/3 channel / zero-error list decoding, and Li–Shi §1.1 (Nov 2026 survey of upper bounds). No upper bound on $R_k$ for unrestricted codes after DFCD 2022 was found; Della Fiore–Dalai arXiv:2401.16288 and 2505.05239 treat linear codes only. No use of spherical codes, KL, Euclidean embeddings or hyperbolic polynomials for perfect hashing was found.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness (re-derived while writing):**
  - Lemma 2: counting $(T,c)$ pairs, multilinearity; $k=4$ degenerate case.
  - Lemma 3: survivor argument (separating coordinate must lie in $A$; the two non-anchor words take both unused symbols), $\sum 2^{-\tau}\le1$ and Jensen, $\sum_{w\in W}\tau_w=\sum_{w\in C}\tau_w$, anchor-pattern probability $\prod_j Mf_{c_j}/(M-2)_{k-4}\le (M/N)^{k-4}\prod f_{c_j}$ (counts exact because the symbols are distinct and differ from $x_i,y_i$), nonnegativity of summands, $N=M-k+2\ge2$.
  - Lemma 4: Step 1 Hessian of $E^{1/m}$ computed explicitly; real-rootedness of $e_m(z+t\mathbf1)$ via $(k-m)!\,e_m(z+t\mathbf 1)=\frac{d^{k-m}}{dt^{k-m}}\prod(t+z_c)$ checked by coefficient comparison. Step 2: $\sum x_ax_b(v_a-v_b)^2/2=-(v\cdot x)^2$ for $\sum x=0$; Euler identities; cancellation $(k-3)!m(m-1)=c_km^2=(k-1)!$ verified. Step 3: Lemma 5 + Maclaurin give $\frac{(k-2)!}{k}e_{k-2}\le\FK_k/2$. Boundary limit. Equality at uniform and the optimality computation $\frac{k(k-1)}{2k^2}\frac{(k-2)!}{k^{k-3}}=\FK_k/2$.
  - Lemma 5: power-sum computation redone by hand: both sides equal $-p_1^3+(n+1)p_1p_2-np_3$.
  - Theorem 1: Markov fraction, lift, injectivity, inner-product bound, choice of $\eta$ then $n$, dimension $(k-1)n+1\to\infty$, the case $R\ge\FK_k$ excluded via $K(0^+)=0$, monotone fixed-point argument.
  - Remark 1: $\sum_{x,y}\|V(x)-V(y)\|^2=2M\sum\|V\|^2-2\|\sum V\|^2$.
  - Rounding: every printed $\rho_k$ is $\ge r_{\rm hi}$ (asserted in `certify_bounds.py`); every "improves" claim holds against (published − one last-digit unit), since published values are rounded upwards; $k=6$ non-improvement certified from $r_{\rm lo}$.
- **Repairs carried over from the prior working notes:** DFCD values read as 0.16894/0.08475/0.04090/0.01889 (not 0.168941 etc.); DFCD §5 credited for anchor averaging with a fixed pair near uniform frequencies; $k=6$ non-improvement stated in abstract, Section I and Proposition 1; $k=13$ row added.
- **Standalone & formatting check:** abstract 248 words, no displayed math/cites/refs; IEEEkeywords; `\thanks`, `\hypersetup`, `\markboth`, Acknowledgment disclaimer as in the exemplar; no `amsthm` (one stray `\qedhere` removed); all 19 BibTeX entries cited.
- **Build:** `tectonic -X compile main.tex`: 14 pages, 0 errors, 0 undefined references/citations, 0 overfull hboxes.
- **Issues for the fresh referee to scrutinize:**
  1. Lemma 4 Step 1 relies on Gårding's concavity theorem and the cone characterization; primary text not read this round.
  2. Whether Remark 1's claim "Theorem 1 is to FK as KL is to Plotkin" is fair framing (Fredman–Komlós's original proof averages anchors and pairs; the remark shows the embedding reproduces exactly $\FK_k$).
  3. Table I $k=4$ row: comparator is DGR's abstract value 0.31477; the author's own earlier preprint on $k=4$ (0.309011) is not cited; an unrefereed internal working note claims $R_4<0.2879$, which, if verified, would supersede the $k=4$ row. The paper's main claims ($k\ge5$) are unaffected.
  4. The DGR full text and the exact form of its $k=4$ minimum-distance argument (relevant to positioning, not to correctness).
  5. Section VI lower-bound remark ($R_6>0.0044890959$) is tangential; the referee may prefer to drop it.

#### Build check record
- `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound`: exit 0; no error or warning for this slug (0 errors, 0 undefined references/citations, 0 overfull hboxes, 0 hyperref warnings; the run's two warnings concern other manuscripts).
- `python3 scripts/stamp_paper_dates.py --check`: exit 0 (date line "Draft of December 13, 2026" matches `last_reviewed`).

## Known Limitations / Fatal Weaknesses (if any)

- No Lean formalization of any analytic result (blocking under §1.6).
- Gains are small and decay exponentially in $k$; the $k=6$ case is not improved; the order of $R_k$ is untouched.
- Comparison with published values is carried out only for $k\le13$; for $k\ge14$ improvement over Guruswami–Riazanov is expected (Remark 2) but not checked.
- $(b,k)$-hashing with $b>k$ is not treated.

## Concrete Next Steps

1. Lean 4 formalization of Lemmas 2–5 and Theorem 1 (planned PaperProofs module `PerfectHashingSpherical`), with Gårding concavity of $e_m^{1/m}$, Schoenberg's criterion, Maclaurin and the KL bound as explicit cited hypotheses if not available in Mathlib.
2. Fresh-context adversarial referee pass (Pass 2), including the five issues above.
3. Optional: read Gårding 1959 / Renegar 2006 and the DGR accepted manuscript first-hand.
4. Optional mathematical extensions that would move this toward a Full Paper: combine the embedding with prefix conditioning (target: beat 0.08475 at $k=6$); a stability version of Lemma 4; the $(b,k)$ case.
5. Coordinator re-verification (`stamp_paper_dates --check`, `check_papers --compile`, slug registration, site rebuild) before any validation.
