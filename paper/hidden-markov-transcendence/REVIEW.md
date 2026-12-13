---
paper: hidden-markov-transcendence
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass-2 fresh-context referee: no mathematical error found in a line-by-line audit (truncation, restricted towers, Baire transfer across p_G=0, ADH hypotheses, composition lemma all sound; cyclotomic poles re-verified to n<=12 by an independent method). Genuine but Ostrowski-type result of Note depth (N4/S3/E4); title overclaimed scope and was corrected; held at major-update because 14 of 16 numbered results have no Lean backing."
next_steps: "1) Lean work queue (Round 1 list); blocking. 2) Reclassified as Note: tighten, and consider demoting Proposition 4 (ADH refinement, unused) to a remark to drop a cited unformalized dependency. 3) Inspect Blackwell (1957) and Ordentlich-Weissman (2006) through a legitimate route (non-blocking per 1.3 if unavailable; both are cited only for background or via restatements). 4) Drafter to confirm the retitling and the added Ostrowski/Jacquet-Seroussi-Szpankowski positioning. 5) Fresh referee pass after Lean work, then coordinator verification."
tags: [hidden-markov-process, entropy-rate, gilbert-elliott-channel, channel-capacity, closed-form, differential-transcendence, algebraic-differential-equations, blackwell-measure]
---

# Peer Review & Editorial Ledger: `hidden-markov-transcendence`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). **Round-2 referee decision: Note Preprint** (see Round 2 below; scores N4/S3/E4, Correctness capped by the Lean gate). The project decided to draft before formalizing, so the paper was drafted despite the §1.6 Lean gate. It stays here until the Lean work queue below is done and a Pass-2 referee has signed off.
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
| Proposition 2 (cyclotomic poles, residue $w_n\kappa_{2n}^2$) | finite range $n\le12$ cross-checked exactly by `attempts/hidden-markov-entropy-rate/code/referee_poles_exact.py` and, independently, by the Round-2 referee's integer $x$-series method (Round 2 below); neither proves the all-$n$ statement | `NONE` |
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
| Jacquet, Seroussi & Szpankowski (2008) | Published abstract and theorem statements via PubMed Central (PMC2630234); metadata via Crossref (DOI 10.1016/j.tcs.2008.01.012) | https://pmc.ncbi.nlm.nih.gov/articles/PMC2630234/ | Added in Round 2. Abstract (Lyapunov-exponent explanation of the "elusiveness of explicit expressions"; small-noise Taylor approximation); Thm 2 ($H=H(X)+f_1\varepsilon+O(\varepsilon^2)$). |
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

### Round 2 (2026-12-13, independent fresh-context referee, Pass 2)

**Disposition.** `major-update`; **Note Preprint** (not Full Paper). No mathematical error found. Blocking: Lean gate (14 of 16 numbered results `NONE`).

**Scores (1–5).**
- Correctness & Rigor: **4/5**. Mathematics: no error or gap found in a line-by-line audit (below). Rubric 5/5 is unattainable until the Lean queue is done; only Lemma 6 is `MATCH`.
- Originality & Technical Novelty: **4/5**. Two parts are genuinely new: the cyclotomic pole structure of the high-noise coefficients, and its square-of-cumulant residue obtained through detailed-balance path reversal. The linearisation is a variant of Ostrowski's Theorem 3 (1920), and the counting is his Theorem 4 extended to thin functions. The Gilbert–Elliott part is a routine adaptation.
- Significance & Scope: **3/5**. It settles, in a precise form, folklore that has been repeated since Blackwell. It has no computational consequence, and it leaves special values and parametric special functions open; those special functions are exactly where entropy closed forms usually live.
- Clarity, Conciseness & Exposition: **4/5**. Clear roadmap and comparison table, routine estimates in appendices, and honest scope paragraphs. 21 pages is long for a Note; Proposition 4 and App. C could be shortened.

**Full vs Note.** The paper contributes one new structural computation (Prop. 2) inside a 1920 architecture. It has a second, easier application (the Lambert series) and a formal corollary (the class exclusion, which follows from the transcendence-degree growth by counting). This is Note depth. Significance 3 fails the Full-Paper bar.

**Strongest Case for Rejection.**
1. *The method is Ostrowski's.* Ostrowski proved in 1920 that $\sum x^nn^{-s}$ satisfies no algebraic PDE and is not a superposition of unary analytic and multivariate algebraic functions (Thms 2–4 of the translation, arXiv:2211.02088v1, checked this round). He did this through exactly this truncation-plus-counting architecture, so a strict editor would say the new content is "compute where the expansion coefficients have poles".
2. *The excluded class is the class of functions with lower differential dimension.* Theorem 2 is therefore a formal consequence of Theorem 1. It cannot touch $\mathrm{Li}_s$ (Ostrowski's own function), Hurwitz $\zeta$ or parametric ${}_2F_1$, and it says nothing about numerical values.

*Why not fatal.*
- No prior exclusion theorem of any kind exists for either quantity (searches below).
- The pole computation is not routine: the square residue needs the reversal identity to exclude cancellation.
- The statements are exact and honestly scoped.

These points support a Note, not rejection.

**Duty items checked first (all sound).**
1. *Appendix A truncation.*
   - The support bound $M\le|a||\eta|/(1-|a|-|\eta|)$ follows from stationarity, using $|1+s\eta U|\ge1-|\eta|$. Only small $\eta$ is needed for each fixed $|a|<1$.
   - $m_i=x^i\mathbb E g_i(U)$ uses $\Pr[s\mid U]=(1+s\eta U)/2$.
   - The Cauchy remainder is $O(|U|^{2K+2})=O(t^{K+1})$.
   - Finite iteration: $m=\sum_{l\le K}B^lc+B^{K+1}m+O(t^{K+1})$ with $B=O(t)$ and $m$ bounded.
   - Two clarifications were added to the text. First, $T_{ij}$ is a *polynomial* in $t$ (the old text said "convergent power series"). Second, the formal $m_j$ has order $\ge j$, so the terms with $j>K$ drop modulo $t^{K+1}$ and the truncated formal system has a unique solution.
2. *Restricted towers, Step 3.*
   - $\mu$ is the minimal polynomial over $L_0=\K(\tilde e_{<l})$ (values only).
   - $\partial_k$ of its coefficients lies in $\K(J_1(\tilde e_{<l}))$.
   - By induction, $\partial^\gamma\tilde\theta\in\K(J_{|\gamma|}(\tilde e_{<l}),\tilde\theta)$, so the derivative orders stay within $J_N$.
   - Nondegeneracy keeps $\tilde R\ne0$.
3. *Baire transfer across $p_G=0$.*
   - Han–Marcus Thm 1.1 (arXiv v4, re-read: conditions 1–2 verbatim) holds at $\varsigma=0$. Column $(G,1)$ is zero; $(G,0)$ and $(B,0)$ are positive for output 0; $(B,1)$ is positive for output 1. All entries are positive for $\varsigma\neq0$. So $\bar H(E)$ is analytic on the connected $\mathcal W$.
   - The minors are polynomials in the $(b,g,p_B)$-partials, hence analytic on $\mathcal W$ and nonzero at $u_*$. Their nonvanishing sets are open and dense in $\mathcal D'$, and $\varsigma\mapsto\varsigma^2$ is a homeomorphism $\mathcal D'\to\mathcal D$.
   - Sound. Pedantic point: the minors are built from $1-\bar H(E)$, which equals $C_{\rm GE}$ on $\mathcal D$; this is harmless.
4. *ADH hypotheses.* I read the JAMS journal version (author-hosted copy; §1.1 and Thm 1.2, pp. 477–478) this round.
   - Case Q: $K=\mathbb C(x^{1/*})$, $\rho f=f(qx)$ with $q$ not a root of unity, $\partial=x\,d/dx$, $F_0$ the Puiseux series.
   - Thm 1.2 requires a monic order-$n$ equation with coefficients in $K$, and concludes "$f\in K$ or hypertranscendental over $K$".
   - The homogenised equation divides by $c(1+qz)$ to become monic with coefficients in $\mathbb C(z)\subset K$. I verified it by hand from $L(z)-cL(qz)=1/(1+z)$.
   - $L$ has a Taylor series at 0 (radius 1). The continuation from $z=1$ to $0$ avoids the poles $-q^{-n}\le-1$.
   - Correct.
5. *Holonomic examples.*
   - Appell $F_1$–$F_4$ and Lauricella $F_A,F_B,F_C,F_D$ with fixed parameters satisfy finite-rank systems: rank 3 for $F_1$, 4 for $F_2$–$F_4$, $n+1$ for $F_D$, $2^n$ for the others. These express all derivatives through finitely many over $\mathbb C(v)$, so they are D-finite in Lipshitz's sense, and $\omega_H=O(1)$.
   - Correct. Optional: cite a standard source for the ranks.
6. *Composition lemma (Lemma 1).*
   - Substitution is a $\mathbb C$-algebra homomorphism, and an algebraically independent set of images has algebraically independent preimages.
   - Lemma 3, Step 4 correctly uses $\operatorname{trdeg}_{F_{l-1}}F_{l-1}(S)\le\operatorname{trdeg}_{\mathbb C}\mathbb C(S)$.
   - Correct.
7. *Independent exact pole check to $n\le12$.*
   - I wrote a new stdlib+numpy script (scratch, not archived), with a method different from the drafter's factored-cyclotomic $\mathbb Q(x)$ arithmetic:
     - every $[t^k]m_i$ is an *integer power series in $x$* (with $d_i=\sum_rx^{ri}$), to $x^{899}$;
     - kernel coefficients come from the literal $u$–$\eta$ expansion, with $L_{ij}$, $|i-j|$ leading orders and $T_{i0}=t^i$ asserted;
     - $c_k$ is multiplied by the a-priori denominator $\prod_{i\le k/2}(1-x^i)^{k-2i+1}$ (degree 650 at $k=24$), and I **checked** that the product is a polynomial (all coefficients beyond its degree vanish up to $x^{899}$);
     - each $\Phi_n$ is then removed by exact integer division.
   - Result for $k\le24$:
     - $\Phi_n$ is absent from $\operatorname{den}c_k$ for $k<2n$;
     - $\Phi_n$ occurs exactly once in $\operatorname{den}c_{2n}$;
     - $(1-x^n)c_{2n}\equiv w_n\kappa_{2n}^2\pmod{\Phi_n}$ for all $n\le12$, with the last value $128885708661085120756132381340991488/69$, matching the drafter's;
     - the exponent pattern $\Phi_n^{k-2n+1}$ holds for all $n\le k/2\le12$;
     - $c_2,c_3,c_4$ match their closed forms to $x^{79}$.
   - Run time is about 1 s.
   - *Numerical cross-check of Lemma 5* (not in the paper). At $(a,\eta)=(0.5,0.3)$, $\sum_{k\le21}c_k(x)t^k=0.00127912616327$. Exact block entropies give $\ln2-H(Y_n\mid Y^{n-1})$ equal to the same value within $7\times10^{-14}$ (floating-point floor) for $n=16$–$22$.
   - *Gilbert–Elliott face cross-check.* The renewal value $0.6089401872246$ nats equals $H(E_{22}\mid E^{21})$ to $8\times10^{-13}$. Also $r=3/10$, $u_*=(7/20,1/15,0,5/14)$, and $\partial_z^2\Phi=\Psi(1/3,z)$ at $z=1$ by finite differences.

**Rest of the line-by-line audit (sound).**
- Lemma 4: minimal-degree choice, the order bookkeeping $2m>m+s$, and exact pole orders $e+i$.
- Theorem 1:
  - the affine and Euler-operator substitutions are invertible over $\mathbb C(a,\eta)$;
  - the formal identity follows from joint analyticity;
  - the $2\varphi(n)$ new simple poles $a_0^2=\zeta$ have $\delta(a_0)\ne0$;
  - the $\deg_aN$ count.
- Lemma 6: Lean `MATCH` re-read; `L i 0 = 1` and `L i i = 1` for all $i$, plus the axiom guard.
- Prop. 2:
  - unimodal leading-order paths only;
  - the descent recursion $D_i=w_i+\sum_kd_kL_{ki}D_k$, with the destination carrying $d_k$, and the reversal $D_i=w_iB_i$;
  - $A_i=\mathbb EV^{2i}$ and cumulants $\kappa_{2i}d_i$;
  - $\kappa_{2n}=(2n-1)![z^{2n-1}]\tanh$, with signs alternating and nonzero.
- Lemma 2 (App. B): the separant and initial are nonzero by minimality; repeated derivatives are linear in the new leader with coefficient $S(H)$; $|\mathrm{Free}_N|$ bound.
- Lemma 7: $\operatorname{tr}M$, $\det M$, $w_0=h$, $\sum w_n=1$ and $\lambda\ne\mu$ give uniqueness; stationary renewal $rT_n$; the telescoping; $\partial_z^2\Phi$.
- Prop. 3: the coefficients $f_k=(-1)^k/(1-cq^k)$; the real open set is a uniqueness set; the asymptotic dominance of $\vartheta_{j^*}q^{-me^*}m^{j^*}$.
- Theorems 3 and 4: the face bound $\binom N2-2$ via $K_1=\K(\ln A,\ln\lambda)$; the residual set meets the open dense set of nondegenerate points.
- Prop. 4: correct, as in item 4.

**Errors and fixes applied this round** (main.tex, references.bib, README.md; recompiled clean with `check_papers.py --compile`: 0 errors, 0 undefined, 0 overfull; 21 pp.).
1. **Title overclaimed scope (fixed).** The old title asserted differential transcendence of "Blackwell's hidden Markov entropy rate" (the general family) and of "the Gilbert–Elliott capacity" (four variables). The paper proves differential transcendence only for the 2-parameter binary symmetric case, and for GE only on generic surfaces. Its own Scope section says the four-variable PDE question is open, and a slice result does not lift to the full family. New title: *Differential Transcendence of the Binary Symmetric Hidden Markov Entropy Rate and Closed-Form Exclusion for the Gilbert–Elliott Capacity*. `pdftitle`, `\markboth` and the README heading were updated to match. The companion-page title will follow on the next site build.
2. **Misattribution (fixed).** The text said the "no closed form" statement is "repeated in [Han–Marcus 2006]". Han–Marcus (arXiv v4, intro) say only that the integral formula "appears to be difficult to evaluate". The citation was replaced by Jacquet–Seroussi–Szpankowski (2008), whose abstract speaks of the "elusiveness of explicit expressions". JSS was also added to the prior-work paragraph (Lyapunov-exponent view and small-noise expansion); it was a missing core reference.
3. **Positioning against Ostrowski sharpened.** A paragraph now states that Ostrowski (answering Hilbert) proved that $\sum x^nn^{-s}$ satisfies no algebraic PDE and is not a unary/algebraic superposition [Thms 2–4], and that Theorems 1–2 are results of the same type. The Scope paragraph now notes that $\mathrm{Li}_s(z)$ is Ostrowski's function, so counting methods cannot exclude it.
4. **Appendix A clarifications** (item 1 above).
5. **Verification remark.** "Checked by independent readers" implied human readers. It now reads "cross-checked independently (see the Acknowledgment)".

**Literature/novelty search this round.**
- Searched: web for "entropy rate hidden Markov differentially algebraic / hypertranscendental / non-holonomic / not D-finite"; and "Lyapunov exponent random matrix products differentially transcendental / algebraic differential equation closed form".
- Grepped: Zuk et al. ICC (cs/0510005v1); Han–Marcus v4; Pfister v1; Jurgens–Crutchfield v1.
- Found no exclusion, non-holonomicity or differential-transcendence result for HMP entropy rates, FSC capacities or top Lyapunov exponents.
- Explicit-formula results exist only in degenerate settings: a singular matrix (Lima–Rahibe 1994), rank one (Altschuler–Parrilo 2020), and special noise models (Marchand–Mulherkar–Nachtergaele). These are seen as search snippets only and not cited; the face $p_G=0$ is the analogous degenerate case here.
- Verified this round:
  - Zuk et al. ICC [10] = Ordentlich–Weissman, "On the optimality of symbol-by-symbol filtering and denoising", which matches the bib entry; and "proved $\bar H=\log2-2\mu^4\delta^2+o(\delta^2)$";
  - Pfister p. 2 Blackwell quotation, verbatim;
  - Jurgens–Crutchfield, lines stating "Blackwell showed ... no closed-form expression".

**Remaining blockers.**
1. Lean gate (§1.6): 14 of 16 numbered results are `NONE`. This blocks validation.
2. Blackwell (1957), Ordentlich–Weissman (2006) and Peres (1992) are not inspected. They are used only as background or via verified restatements, so this does not block if they stay unavailable.
3. Note tightening (non-blocking):
   - demote Prop. 4 to a remark, or drop it; it is unused and adds a cited unformalized dependency to the Lean ledger;
   - compress App. C;
   - aim at about 15 pp.
