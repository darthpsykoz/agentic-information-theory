---
paper: hidden-markov-transcendence
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass-0/1 draft. Proves that Blackwell's symmetric binary HMP entropy rate satisfies no algebraic PDE and that it and the Gilbert-Elliott capacity lie outside an explicit closed-form class (arithmetic, algebraic, arbitrary unary analytic, holonomic, two-variable DA functions) on every open set. Re-derived line by line with no gap found. Held at major-update: only the detailed-balance identity is Lean-verified, a fresh-context referee pass is pending, and Blackwell (1957) was not inspected directly."
next_steps: "1) Fresh-context adversarial referee pass (Pass 2). 2) Lean work queue: valuation-pole lemma, restricted-tower counting, ranking bound, cyclotomic pole proposition, Lambert-series independence (in that order); the analytic inputs (Han-Marcus analyticity, filter truncation, renewal formula) are the hardest. 3) Inspect Blackwell (1957) and Ordentlich-Weissman (2006) through a legitimate route. 4) Referee to confirm the Full-Paper vs Note classification."
tags: [hidden-markov-process, entropy-rate, gilbert-elliott-channel, channel-capacity, closed-form, differential-transcendence, algebraic-differential-equations, blackwell-measure]
---

# Peer Review & Editorial Ledger: `hidden-markov-transcendence`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The project decided to draft before formalizing, so the paper was drafted despite the §1.6 Lean gate. It stays here until the Lean work queue below is done and a Pass-2 referee has signed off.
- **Preprint category:** `Full-Paper Preprint` (provisional). Justification by contribution depth:
  - It gives the first theorems that exclude a stated formula class for two classical closed-form problems: Blackwell 1957 and Gilbert–Elliott / Mushkin–Bar-David.
  - One reusable architecture covers both: valuation–pole linearisation, a pole mechanism, and restricted transcendence-degree counting. Only the pole mechanism differs between the two problems.
  - It contains a genuinely new combinatorial computation: cyclotomic poles of the high-noise coefficients, with residue $w_n\kappa_{2n}^2$ obtained by path reversal and Rademacher cumulants.

  If the Pass-2 referee judges the method too close to Ostrowski (1920), §2 Thm 3–4, a Note classification is defensible; see the Strongest Case below.
- **4-Axis self-scores (drafting agent; must be redone by the Pass-2 referee):**
  - **Correctness & Rigor:** `4/5`. Line-by-line re-derivation found no gap. Three independent agent passes on the underlying arguments agree. The score is capped below 5 because nothing except Lemma 6 is Lean-verified and Blackwell 1957 was not inspected.
  - **Originality & Technical Novelty:** `4/5`.
    - New: the pole structure of the high-noise coefficients, the Lambert-series pole argument, and the thin-class extension.
    - Classical: the linearisation and the counting are Ostrowski's. The paper credits this explicitly.
  - **Significance & Scope:** `4/5`. It answers the "precisely stated class" alternative of two classical problems. It does not cover special values or parametric special functions, and the paper states both limits in Section I and Section VI.
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I has a roadmap and a comparison table. Routine estimates are in the appendices. The main text runs 21 single-column pages, so a referee may ask for tightening.
- **Standalone compliance:** zero repository leakage. `check_papers.py` forbidden-pattern scan is clean, and the text contains no internal paths, agent names or file names.
- **Build check:** `python3 scripts/check_papers.py --compile hidden-markov-transcendence` gives 0 errors for this paper (see Round 1), with 0 undefined references or citations and 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Method is classical.**
   - The linearisation (Lemma 4) is Ostrowski's 1920 truncation argument, from the proof of Theorem 3 in §2 of the English translation. Ostrowski truncates a Dirichlet series $F=A_i+R_i$, isolates the first nonvanishing term of $\Phi_{\mu\nu}$, and obtains a linear expression (15) in $\phi_i$. Lemma 4 does the same with poles of rational coefficients in place of degrees of polynomial coefficients.
   - The counting (Prop. 1) is Ostrowski's Thm 4, extended to thin functions.
   - A strict editor could therefore call the contribution "one new pole computation plus a known method".
   - **Response:** the paper credits Ostrowski at both places. The substantive new content is the following, which no prior source contains (see the novelty check below):
     - the cyclotomic pole structure with a square-of-cumulant residue (Prop. 2), which needs the detailed-balance reversal to rule out cancellation;
     - the observation that the Gilbert–Elliott face reduces to a two-variable Lambert series with moving poles (Lemma 7, Prop. 3);
     - the application to two named open problems.
   - The objection supports a Note classification more than a rejection.
2. **Scope may look like a loophole.** Excluding a formula class could be dismissed as defining away the problem. **Response:** both problem statements ask explicitly for "a proof that no expression of a precisely stated class exists". The class is large: it contains every elementary formula, every unary special function (Γ, ζ, W), all holonomic functions of any arity, and Ostrowski's classical class. The limits are stated prominently: special values, parametric ${}_2F_1$, Hurwitz ζ, and the four-variable PDE question for Gilbert–Elliott. This is not a degenerate edge case, because the exclusion holds on every open set of the problem's own domain.
3. **Gilbert–Elliott part is weaker.** Theorem 3 only concerns generic two-dimensional slices, and the four-variable PDE question is open. **Response:** this is stated in Table I, in the Scope subsection, and as open problem 3. The formula-class exclusion (Theorem 4) is nevertheless on the full four-parameter domain.
4. **Length.** 21 pages for two theorems plus machinery. The appendices could be compressed.

None of these is fatal in my judgment. Items 1 and 4 bear on Full vs Note.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Numbering follows the compiled PDF: Lemmas 1–7, Corollary 1, Propositions 1–4, Theorems 1–4.

| Stated result in `main.tex` | Backing Lean declaration / certified script / citation | Verdict |
|---|---|---|
| Lemma 1 (composition does not raise trdeg) | — | `NONE` |
| Lemma 2 (ranking bound $\omega_H(N)\le\lvert\gamma^*\rvert\binom{N+r-1}{r-1}$), proof in App. B | — | `NONE` |
| Corollary 1 (examples of thin functions) | — | `NONE` |
| Lemma 3 (restricted towers) | — | `NONE` |
| Proposition 1 (counting principle) | — | `NONE` |
| Lemma 4 (valuation–pole lemma) | — | `NONE` |
| Lemma 5 (high-noise expansion), proof in App. A | analyticity input: Han–Marcus, IEEE TIT 2006, Thm 1.1; the rest is unformalized | `NONE` (analytic input `CITED`) |
| Lemma 6 (detailed balance $w_iL_{ij}=w_jL_{ji}$ for $1\le i<j$; $L_{i0}=L_{ii}=1$) | `InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal.detailed_balance`, `.L_to_zero`, `.L_diag` | `MATCH` |
| Proposition 2 (cyclotomic poles, residue $w_n\kappa_{2n}^2$) | finite range $n\le12$ cross-checked exactly by `attempts/hidden-markov-entropy-rate/code/referee_poles_exact.py`, which does not prove the all-$n$ statement | `NONE` |
| Theorem 1 (no algebraic PDE for $\bar H$) | — | `NONE` |
| Theorem 2 ($\bar H\notin\mathcal E^{\rm thin}$ on open sets) | — | `NONE` |
| Lemma 7 (renewal formula on face $p_G=0$) | $w_n$ formula checked exactly at rational points by `attempts/gilbert-elliott-channel-capacity/code/referee_transcendence_check.py` (checks 1–2) | `NONE` |
| Proposition 3 (Lambert series $\Psi$ has algebraically independent partials) | degree-≤2 window certified mod $p=1000003$ (check 7 of the same script), which does not prove the statement | `NONE` |
| Theorem 3 (generic GE slices: trdeg $\ge\binom N2-2$, no PDE) | analytic inputs: Han–Marcus Thm 1.1, Mushkin–Bar-David Prop. 4 | `NONE` (inputs `CITED`) |
| Theorem 4 ($C_{\rm GE}\notin\mathcal E^{\rm thin}$ on open subsets of $\mathcal D$) | — | `NONE` |
| Proposition 4 (one-parameter refinement) | Adamczewski–Dreyfus–Hardouin, JAMS 34 (2021), Thm 1.2 Case Q; the reduction is unformalized | `CITED` + `NONE` |
| Remark 1 / App. C exact computations | `attempts/hidden-markov-entropy-rate/code/referee_poles_exact.py`, `referee_block_entropy_check.py`; `attempts/gilbert-elliott-channel-capacity/code/referee_transcendence_check.py` | `NUMERIC` (consistency checks only, not numbered results) |

**Counts over the 16 numbered results:**

| Verdict | Count | Results |
|---|---|---|
| `MATCH` | 1 | Lemma 6 |
| `CITED` | 1 | Proposition 4, through ADH; its reduction is still `NONE` |
| `NONE` | 14 | all other numbered results |

There are also 3 external published inputs marked `CITED`: Han–Marcus Thm 1.1, Mushkin–Bar-David Prop. 4, and ADH Thm 1.2. The exact-arithmetic scripts are `NUMERIC` support rows, not numbered results.

**Lean work queue** (suggested order, easiest first):
1. Lemma 1.
2. Lemma 2: a ranking argument over `MvPolynomial`.
3. Lemma 4: formal power series over `RatFunc ℂ`; pure algebra.
4. Proposition 3 from Lemma 4, plus asymptotics of rational functions.
5. The combinatorial core of Proposition 2.
   - Path-sum and reversal, building on the existing `HiddenMarkovHighNoiseReversal`.
   - The moment–cumulant identity $A_n=\kappa_{2n}d_n+P_n$.
   - Positivity of the tangent coefficients.
6. Lemma 3 and Proposition 1: transcendence degree over germ fields. This is heavy.
7. Lemma 5 and Lemma 7. These need stationary filters, entropy rates and analyticity, so the Han–Marcus input would have to be stated as a hypothesis.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Han & Marcus (2006) | arXiv math/0507235**v4** (author version of IEEE TIT 52(12):5251–5266) | https://arxiv.org/abs/math/0507235v4 | Thm 1.1, both conditions; the remark that it holds if all entries are positive; vector real parameter allowed. Journal metadata via Crossref (DOI 10.1109/TIT.2006.885481). |
| Mushkin & Bar-David (1989) | Published IEEE TIT 35(6):1277–1290 scan (MIT 6.441 reading copy) | https://web.mit.edu/6.441/www/reading/IT-V35-N6.pdf | Def. 1, (2.4)–(2.9a); indecomposability for $-1<\mu<1$ (p. 1280); (2.28); Prop. 4, (2.29) (p. 1281); recursions (2.15)–(2.16) including $p_G=0$. |
| Adamczewski, Dreyfus & Hardouin (2021) | Published JAMS 34(2):475–503 (author-hosted copy of journal version) | https://adamczewski.perso.math.cnrs.fr/Hypertranscendence.pdf | §1.1, Case Q (field $K=\mathbb C(x^{1/*})$, $\rho f(x)=f(qx)$, $\partial=x\,d/dx$, $F_0$ = Puiseux series), Thm 1.2 (p. 478), Remark 1.4. |
| Ostrowski (1920) | English translation by Hansen–Stone–Wolfson, arXiv:2211.02088**v1**; German original (Math. Z. 8:241–298) not read | https://arxiv.org/abs/2211.02088 | Introduction; §2 proof of Thm 3 (truncation $A_i+R_i$, eq. (14)–(17)); Thm 3; §3 Lemma 1, improper functions, Thm 4. |
| Zuk, Domany, Kanter & Aizenman (ICC 2006) | arXiv cs/0510005**v1** | https://arxiv.org/abs/cs/0510005 | Almost-memoryless expansion eq. (29) and the sentence attributing $\bar H=\log2-2\mu^4\delta^2+o(\delta^2)$ to Ordentlich–Weissman [10]. Pages 1598–1604 via Crossref. |
| Zuk, Domany, Kanter & Aizenman (SPL 2006) | arXiv cs/0510016 (downloaded); metadata via Crossref | https://arxiv.org/abs/cs/0510016 | Background citation only (expansions). |
| Zuk, Kanter & Domany (J. Stat. Phys. 2005) | arXiv cs/0507060 (downloaded); metadata via Crossref | https://arxiv.org/abs/cs/0507060 | Background citation only (low-noise expansion). |
| Pfister (2010) | arXiv 1001.1214**v1** | https://arxiv.org/abs/1001.1214 | Blackwell quotation (p. 2); Thm 2.22 (Blackwell integral); §3.5 high-noise example, eq. (3.6)–(3.7). This degenerates to order $\theta^4$ for symmetric chains, consistent with $c_1=0$. |
| Jurgens & Crutchfield (2021) | arXiv 2008.12886**v1**; journal metadata via Crossref (J. Stat. Phys. 183(2), art. 32) | https://arxiv.org/abs/2008.12886 | Abstract and the informal "no closed-form expression" statements (lines near §I–II). |
| Ordentlich & Weissman (2006) | **Not inspected** (no open copy found). Content used only as restated by Zuk et al. ICC 2006; metadata via Crossref | DOI 10.1109/TIT.2005.860432 | Cited only for the almost-memoryless leading term. |
| Blackwell (1957) | **Not inspected.** The Mathnet Russian translation (Matematika 3(5):143–150, 1959) is behind a login page; no route was circumvented | — | Integral formula checked through Han–Marcus (2.4) and Pfister Thm 2.22; quotation taken from Pfister p. 2 and marked "quoted in" in the text. **Action item.** |
| Birch (1962) | Metadata via Crossref; content via Han–Marcus 2008 (arXiv 0810.2144) use of Birch bounds | DOI 10.1214/aoms/1177704462 | Background only. |
| Peres (1992) | **Not inspected**; cited only as Han–Marcus's stated source of their proof idea | — | Background only. |
| Gilbert (1960), Elliott (1963) | Metadata via Crossref; not read | DOIs in bib | Background only (model origin). |
| Kolchin (1973) | **Not inspected** | — | Cited only as context for Lemma 2, which is proved in full in App. B and does not rely on it. |
| Lipshitz (1989) | Metadata via Crossref; not read | DOI 10.1016/0021-8693(89)90222-6 | Cited only for the standard definition of D-finite (finite-dimensional span of derivatives). |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

**Mathematical correctness.** Every step was re-derived independently of the attempt files. The steps covered:
- the filter update and its posterior identity;
- the entropy series $\ln2-h((1+y)/2)=\sum w_iy^{2i}$;
- the leading kernel orders (the $q=2\min(i,j)$ argument and $\binom{1-2i}{2j-2i}=\binom{2j-2}{2i-2}$);
- the path costs and the ascent/descent sums;
- the reversal $D_i=w_iB_i$, by induction with detailed balance;
- the Rademacher cumulant identity and the nonvanishing of $\kappa_{2n}$;
- Lemma 4, including the minimality and order bookkeeping $2m>m+s$;
- the pole count with the common-denominator argument;
- the renewal face: trace, determinant, $w_n$, the telescoping, $r=3/10$ at $u_*$ by hand, and $\partial_z^2\Phi=\Psi(\lambda q^2,z)$;
- the asymptotics of $Q(q^{-m},m)$;
- the Baire transfer, run in $(b,g,\varsigma,p_B)$ with $p_G=\varsigma^2$ so that Han–Marcus applies across the face;
- the applicability of ADH Case Q.

**Reproducibility.**
- `referee_poles_exact.py 16` was re-run today and printed `ALL CHECKS PASS` for $n\le8$. The $n\le12$ claim in Remark 1 rests on the earlier referee's `K=24` run and an independent flint run, both logged in the attempt files.
- `referee_transcendence_check.py` was re-run today and printed `ALL CHECKS PASS`.

**Gaps found and resolved while drafting:**
1. *Kolchin dependence removed.* The earlier attempts cited Kolchin's dimension polynomial for $\omega_H(N)=O(N)$ (two-variable DA $H$) without inspecting it. Lemma 2 now gives a complete elementary ranking proof (App. B) of $\omega_H(N)\le|\gamma^*|\binom{N+r-1}{r-1}$.
2. *GE two-variable DA extension upgraded from sketch to proof.* The GE referee's Claim 6 was a sketch because of a "relation persistence" step under substitution. Lemma 1 (composition cannot raise transcendence degree) makes that step unnecessary. The GE exclusion (Theorem 4) therefore covers the full thin class, the same class as for the HMP.
3. *Prior art sharpened.* Ostrowski's Thm 3 (proof in §2) already contains the truncation-linearisation of Lemma 4, for Dirichlet series with polynomial coefficients. The attempt files credited Ostrowski only for the counting. The manuscript now credits the linearisation too and positions the novelty in the pole mechanisms.
4. *Analyticity domain.* Han–Marcus is applied in $(b,g,\varsigma,p_B)$ with $p_G=\varsigma^2$ on the connected set $\mathcal W$. This makes "analytic up to the face" precise, so the minors are analytic on a connected set containing both $\mathcal D'$ and $u_*$.
5. *Constructions made point-independent.* A thin-step function on a connected domain is used at a nearby point $g(u)$, not at the base point. The identity theorem makes $\omega_H$ base-point independent; this is stated in §II.

**Standalone and formatting checks.**
- IEEEtran 12pt one-column with `newtxtext`; no amsthm.
- Abstract of 249 words, with no displayed math and no citations.
- `IEEEkeywords`, `\markboth` short title, `\thispagestyle{plain}`.
- `\thanks` and Acknowledgment follow the house pattern, with an honest disclosure that Lean formalization is in progress and that only one identity is Lean-verified.
- All 17 BibTeX entries are cited.

**Open issues for the fresh-context referee (Pass 2):**
1. Lemma 3, Step 3: confirm that differentiating the minimal polynomial over $L_0=\mathbb K(\tilde e_1,\dots)$ (values only) keeps derivative orders within $J_{|\gamma|}$.
2. Lemma 5 / App. A: check the uniform truncation estimate and the "substitute $K+1$ times" step for fixed $a$, including near $|a|\to1$, where the support bound needs $|a|+|\eta|<1$ (only small $\eta$ is needed).
3. Proposition 2: check the claim that the singular part at order $2n$ comes only from strictly unimodal leading-order paths. A loop costs at least 1, and $T_{i0}=t^i$ is exact.
4. Theorem 3: check the transfer, in particular that the Taylor coefficients of $f_u$ involve only $(b,g,p_B)$-partials and are analytic on $\mathcal W$ across $\varsigma=0$.
5. Corollary 1(2): confirm that fixed-parameter Appell and Lauricella functions are D-finite in their argument variables.
6. Proposition 4: check the ADH hypotheses, including that $L$ as a germ at $0$ lies in $F_0$ and the equivalence of differential algebraicity for $d/dz$ and $z\,d/dz$ over $K$.
7. Decide Full Paper vs Note, and whether to compress the appendices.
8. Check whether the four-variable PDE question for GE, or the one-variable HMP restrictions, can be closed cheaply. Both are listed as open.

## Known Limitations / Fatal Weaknesses (if any)

- No statement about single parameter values (e.g. $\bar H(0.1,0.1)$), or about transcendence of values.
- Special functions with varying parameters (${}_2F_1$ in all four variables, Hurwitz $\zeta(s,w)$, $\mathrm{Li}_s(z)$) are not excluded.
- GE: no four-variable PDE exclusion.
- Only Lemma 6 is Lean-verified.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Pass 2) with the open issues above.
2. Lean formalization following the work queue above. PaperProofs modules must carry `run_cmd` axiom guards.
3. Inspect Blackwell (1957) and Ordentlich–Weissman (2006) through legitimate access, or ask the project lead for institutional access.
4. Coordinator re-verification of every Lean module (`lake build`, `leanchecker`, `#print axioms`) before any promotion; register the slug in `PAPER_PROBLEMS` (`build.py`) and rebuild the site. Not done here: the drafting agent was instructed not to edit `build.py`.
