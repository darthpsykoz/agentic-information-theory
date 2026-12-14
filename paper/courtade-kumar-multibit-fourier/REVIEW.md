---
paper: courtade-kumar-multibit-fourier
editorial_status: major-update
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Note-level package; Pass 2 (fresh-context adversarial referee) found no mathematical error. (1) New density-free level-one inequality W(A) <= a^2 + a/4 for every subset of the Boolean cube, equality exactly for codimension-2 and -3 subcubes (verified exhaustively over all subsets for n <= 5, every proof step re-derived, box certificate reproduced by an independent re-implementation). It extends the density-1/8 theorem of Fang-Huang (arXiv:2610.40486v1) and gives the sharp average-distance bound (n-1)/2 - 2^{n-3}/M; no prior statement found. (2) B(f) <= 3 for every three-bit quantizer. (3) Dimension-free high-noise optimality of coordinate projections for all two-bit (rho <= 1/64) and three-bit (rho <= 1/4096) quantizers. Seven-bit example credited to Dasari. Pass-2 scores 4/3/3/3 (Correctness capped by the Lean gate); Pass-2 fixes were wording/precision only (envelope-line statement, Delta >= 0, Holder constant rounded up, geometric-mean step, new citation of an unrefereed density-1/16 claim)."
next_steps: "(1) Blocking for validation: Lean 4 formalization of the analytic statements (all rows NONE), or an explicit coordinator decision to accept the certified-numeric rows as numerically proved. (2) Coordinator: run python3 build.py (slug already registered). (3) Optional: sharpen rho_0; attempt the four-bit stop-loss inequality."
tags: [courtade-kumar, boolean-quantization, level-one-fourier-weight, average-distance, ahlswede-katona, binary-symmetric-channel, high-noise, interval-arithmetic, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `courtade-kumar-multibit-fourier`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafter) and Pass 2 (fresh-context adversarial referee, 2026-12-14) complete; blocked only by the Lean gate.
- **Preprint category:** Note Preprint. Justification by contribution depth: there is one genuinely new inequality (Theorem 1) with a non-routine proof and a clean combinatorial corollary. There are two dimension-free high-noise theorems (Theorems 2 and 3) that settle the near-$p=1/2$ regime of the multibit question for $k=2,3$, with explicit but far-from-optimal constants. The original question (smallest $k$ at which coordinates fail, at all noise levels) is not resolved, and the method is shown to be intrinsically high-noise (Remark 1). This is below the Full Paper bar.
- **Pass-2 referee scores (independent, 2026-12-14):** Correctness `4/5` (Lean cap), Novelty `3/5`, Significance `3/5`, Exposition `3/5`. Note; see the Pass 2 log below.
- **Drafter self-scores (Pass 1, NOT an independent referee pass):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived in this pass (see the verification record below). Every finite computation is certified by outward-rounded interval or exact rational arithmetic in `code/`. Capped at 4 because no statement is Lean-verified.
  - **Originality & Technical Novelty:** `3/5`. Theorem 1 is new as far as the search below could determine. Its proof adapts the Fang–Huang two-cosine majorant through a variable threshold $(v+1)/2$ and adds a Fourier-rounding argument near codimension-two subcubes. Theorems 2–3 combine standard tools (hypercontractivity, chi-squared local comparison) with Theorem 1. The two-bit coefficient bound $B\le2$ is not new: it is implicit in Fu–Wei–Yeung (2001) and was stated on Collé's web page with its equality case. The seven-bit violation is not new (Dasari, Nov. 2026).
  - **Significance & Scope:** `3/5`. The average-distance corollary is a natural sharp member of a classical hierarchy. The information-theoretic results are high-noise only, with tiny constants ($\rho\le1/4096$ for three bits). The threshold question stays open, including $k=2$ at intermediate noise.
  - **Clarity, Conciseness & Exposition:** `3/5` (self-assessed). The structure is clear (Sec. I-B/I-C give barrier, ingredient and limits; the casework is in Appendix A). The proofs in Sections III-B, IV and Appendix A are dense and constant-heavy, and a referee may ask for more explanation of the case structure.
- **Standalone compliance:** `main.tex` and `references.bib` contain no repository paths, agent or model names, or internal vocabulary (grep-checked). The first-page footnote names the companion page and the source URL as required. The Collé reference is an external URL that happens to contain the path segment `problems/`.
- **Build check:** `python3 scripts/check_papers.py --compile courtade-kumar-multibit-fourier --strict-bib`. The result is recorded in the Round 1 log below.

## Strongest Case for Rejection (Mandatory Adversarial Check)

An Associate Editor could argue as follows.
(i) The information-theoretic results are perturbative. Coordinate optimality is proved only for $\rho\le1/64$ (two bits) and $\rho\le1/4096$ (three bits). For each *fixed* quantizer the leading-order statement already follows from $B(f)\le k$ and the expansion of Mahdavifar–Beirami. The only gain is uniformity in $f$ and $n$, which a referee may consider technical.
(ii) The two-bit high-noise coefficient bound is elementary (Fu–Wei–Yeung) and was previously stated by Collé. The seven-bit counterexample is Dasari's. So the multibit "headline" reduces to the three-bit coefficient bound.
(iii) Theorem 1 is a one-parameter extension of the very recent Fang–Huang theorem using their majorant. Its proof relies on a computer-assisted box certificate (Appendix A) whose margins are small ($1.5\cdot10^{-6}$ near $v=3$).
(iv) The bound $a^2+a/4$ is not the true extremal profile (Chang and Hamming balls win for $a<0.05$, and $a/2$ wins for $a>1/4$), so the inequality settles no open extremal question beyond density $1/8$.

Why these objections are not fatal for a Note.
On (i): dimension-free uniformity is exactly what distinguishes the theorem from the fixed-$f$ expansion. Without it, "high-noise optimality" says nothing about sequences of quantizers with growing $n$, which is where the known counterexamples live.
On (ii): the paper credits both sources explicitly in Table I and in the text, and claims neither result.
On (iii): the margins are certified with outward rounding, and the casework is fully written out. The variable-threshold idea and the bonus identity are new, and they are what makes the density-free statement possible.
On (iv): the bound is sharp at two densities, yields a sharp average-distance inequality at two code sizes ($M=2^{n-2},2^{n-3}$), and is exactly what the multibit application needs.
The objections support the Note classification rather than rejection. A Novelty or Significance score of 2 would be defensible only if Theorem 1 turns out to be known; the search below found no such statement.

## Verification record of the source claims (STEP 1 of the drafting task)

The source material claimed a package of five results. Each was re-derived line by line, and every numerical check was rewritten in exact rational or rigorous interval arithmetic (`code/`).

| Source claim | Outcome | Notes |
|---|---|---|
| Seven-bit Nordstrom–Robinson quantizer beats 7 coordinates ($k^*\le7$), lexicographic $B=620557597358746804348866732545/88396641372298783362027757568$ | **Verified, but not novel; reported only as a remark** | Reproduced exactly (`nr_seven_bit.py`): weight distribution, $(14,128,5)$ code, exact $B$, certified window $0<\rho\le0.13$. Preempted by S. Dasari, Research Square, posted Nov. 3, 2026 (same construction family; $B=7.01996\ldots$ with a different tie order; balanced $B=1837931/262144$; Gaussian WTA limits). Remark 3 credits Dasari. |
| Balanced seven-bit quantizer with $B=1846761/262144$ | **Dropped** | No code was provided and the greedy balancing procedure is unspecified, so the value could not be reproduced. An earlier source attempt reports a different value ($1846641/262144$). Dasari's balanced example covers the point. |
| Density-free inequality $a\|c(A)\|^2\le a+1/4$, equality iff codimension 2 or 3 | **Verified; Theorem 1** | Re-derived every region. Region I (Cauchy–Schwarz with equality case), Region IV (Hölder, $v\ge3+\sqrt3$), Region II (Fourier rounding plus local comparison; constants recomputed) and Region III (variable threshold; rescaled Fang–Huang majorant; identity $\frac1\alpha\frac{\alpha^2v-1}8=\frac14-\frac{(v-3)^2}{32(v+1)}$ checked symbolically). The IIIa/IIIb casework was rewritten and recertified with a new interval library. The IIIb $k_-=2$ grid was refined to $240\times100$, giving margin $3.43\cdot10^{-5}$; the coarser $60\times120$ grid gave only $1.17\cdot10^{-5}$, below the source's stated $1.5\cdot10^{-5}$. Exhaustive exact check for $n\le4$ and hill climbing for $n\le8$ (`sanity_checks.py`). |
| Uniform high-noise optimality for all 3-bit quantizers, $\rho\le1/4096$ (including the 2-bit theorem and lemmas of an earlier attempt) | **Verified; Theorems 2, 3, Lemmas 6, 9, 10** | Re-derived the fourth-moment expansion, the chain-rule bound, the local comparison identity and its first-order and chi-squared terms, the rounding lemma (including the factor-1/2 disjointness step), the near-balanced lemma and the case split of Theorem 3. All constants are certified (`single_set_certificate.py`). The margin $1.5259\cdot10^{-6}$ exceeds $\delta=20/4096^2\approx1.19\cdot10^{-6}$. Repair: the source used $\Gamma_3<0.9$ with $\rho\le1/64$ (value $0.797$); the paper uses $\rho\le1/512$ in Lemma 10, giving $0.7547<0.76$. |
| Gaussian barrier: $\le16$ cells give $B^{\mathcal G}<3.8721$; also $d\le2k\Rightarrow B^{\mathcal G}\le k$ | **Repaired; Proposition 1 (first part only)** | The source asserted that $g(\mu)=I(\mu)^2/\mu$ is concave on $(0,1)$. This is **false**: $g$ is convex near $\mu=1$ and concave only up to $\mu\approx0.688$. Replaced by concavity on $(0,1/2]$ (proved via $u(s)=(1+s)\bar\Phi(s)-\phi(s)>0$), monotonicity on $[1/2,1]$ and a tangent-line argument; the value is certified (`gaussian_bound.py`). The rate–distortion part ($d\le2k$) is correct but was omitted as peripheral. |
| Stop-loss hierarchy for $k=3,4$ | **Conjectural; open problem (2) only** | The $k=3$ inequality is proved for $m\in[-1,1]^n$, $v\in[2.1,4.74]$ (Lemma 8). The $k=4$ statement is open; at $a=1/16$ it is the density-1/16 subcube problem, related to Fang–Huang Conjecture 3.1. |
| Six-bit construction with $W_1=5.951023$ | **Dropped** | Heuristic (Hartigan–Wong search). No code; it does not cross 6, so it carries no theorem. |
| Low-noise uniform optimality with cutoff $\exp(-(1000k)^{16})$ (separate source attempt) | **Dropped from the paper** | A referee attempt judged it correct. Its significance is low (astronomically small cutoff, and fixed-$n$ low-noise optimality is classical edge-isoperimetry), and its long proof was not re-verified line by line in this pass. |

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No statement is Lean-formalized yet. "NUMERIC" means a finite computation certified by the named script with outward-rounded interval or exact rational arithmetic; the analytic reduction to that computation is in the text.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (cell decomposition, subcube score) | none (pending Lean) | `NONE` |
| Lemma 2 (Fang–Huang majorant) | Fang–Huang, arXiv:2610.40486v1, Lemma 2.3 | `CITED` |
| Theorem 1 (level-one inequality) | analytic: none (pending Lean); finite part: `code/single_set_certificate.py` (Region II, IIIa, IIIb, IV), independently re-implemented in `code/referee_boxes_float.py`; sanity: `code/sanity_checks.py`, exhaustive n <= 5 in `code/referee_exhaustive.c` | `NONE` + `NUMERIC` |
| Corollary 1 (average distance) | none (pending Lean) | `NONE` |
| Corollary 2 ($B\le1+M/4$) | none (pending Lean) | `NONE` |
| Lemma 3 ($av\le1/2$, equality) | none (pending Lean); inequality equivalent to Fu–Wei–Yeung | `NONE` |
| Lemma 4 (variable-threshold stop-loss) | none (pending Lean) | `NONE` |
| Lemma 5 (free coordinates) | none (pending Lean) | `NONE` |
| Lemma 6 (rounding) | none (pending Lean) | `NONE` |
| Lemma 7 (local level-one comparison) | none (pending Lean) | `NONE` |
| Lemma 8 (rescaled two-cosine bound) | analytic: none (pending Lean); boxes: `code/single_set_certificate.py` (cross-check `code/referee_boxes_float.py`) | `NONE` + `NUMERIC` |
| Lemma 9 (entropy estimates) | none (pending Lean); constants in `code/single_set_certificate.py` | `NONE` + `NUMERIC` |
| Theorem 2 (two bits, $\rho\le1/64$) | none (pending Lean); constants in `code/single_set_certificate.py` | `NONE` + `NUMERIC` |
| Lemma 10 (nearly balanced cells) | none (pending Lean); constants in `code/single_set_certificate.py` | `NONE` + `NUMERIC` |
| Theorem 3 (three bits, $\rho\le1/4096$) | none (pending Lean); constants in `code/single_set_certificate.py` | `NONE` + `NUMERIC` |
| Proposition 1 (Gaussian, $\le16$ cells) | analytic: none (pending Lean); value: `code/gaussian_bound.py` | `NONE` + `NUMERIC` |
| Remark 1 ($\rho=1$ failure) | `code/sanity_checks.py` (exact) | `NUMERIC` |
| Remark 2 (five-bit envelope false) | `code/gaussian_bound.py` ($32\,g(1/32)=5.072454$); limit statement cites Yu | `NUMERIC` + `CITED` |
| Remark 3 (seven bits) | `code/nr_seven_bit.py` (exact rational) | `NUMERIC` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Courtade–Kumar (2014) | bibliographic data via Crossref (journal version, DOI 10.1109/TIT.2014.2326877) | doi.org | Problem statement as restated in Mahdavifar–Beirami; DOI verified (note: a sibling manuscript uses the wrong DOI 10.1109/TIT.2014.2325823, which returns 404) |
| Mahdavifar–Beirami (2026) | arXiv:2609.26444v2 (full text) | arxiv.org | Eq. (28) high-noise expansion; Prop. 12; Conj. 13 ($2\le k\le7$); "first target $B(Q)\le7$"; $k\ge8$ shortened-Hamming counterexamples; reference list (used to verify the k=1 proof preprints, Javanmard–Woodruff, Chandar–Tchamkerten and Huleihel–Ordentlich data) |
| Dasari (2026) | Research Square v1 PDF, posted Nov. 3, 2026, DOI 10.21203/rs.3.rs-11585538/v1 | researchsquare.com | Seven-bit NR quantizers; $B$ values; balanced example; WTA limit $\beta_K=K\mu_K^2/(K-1)$; $\beta_{2^k}\lessgtr k$ transition at $k=8$ (eqs. (5)–(8)) |
| Fang–Huang (2026) | arXiv:2610.40486v1 (full text) | arxiv.org | Lemma 2.3 (majorant and equality cases); main theorem at density 1/8; Conjecture 3.1 |
| Yu (2025/2026) | arXiv:2504.02593v2 (full text) | arxiv.org | Thm. 1 (Chang-type bound), Thm. 5 (small-density Hamming-ball optimality), Thm. 6 ($\chi$ with $T=0.21$), Problem 2 (value of $W(1/8)$); numerical comparison of $\chi$ with $a^2+a/4$ (crossover $a\approx0.0893$) |
| Collé (web page) | page updated Nov. 29, 2026, fetched Dec. 14, 2026 | mathematics.distributed.systems | States $\Lambda(Q)\le M/2$ (our $B\le M/2$ via $W\le a/2$), equality iff codim-2 for $M=4$, and high-noise 2-bit optimality on an $f$-dependent neighborhood of $p=1/2$ |
| Fu–Wei–Yeung (2001), Althöfer–Sillke (1992), Ahlswede–Katona (1977), Mounits (2008) | bibliographic data via Crossref; statements as quoted in Yu and Fang–Huang; Mounits read from PDF | doi.org | Average-distance bounds $n/2-2^{n-2}/M$, $(n+1)/2-2^{n-1}/M$; Mounits's improvements are $O(1/n)$ refinements and do not contain $(n-1)/2-2^{n-3}/M$ (Mounits is not cited in the paper) |
| Chang (2002); Impagliazzo–Moore–Russell (2014) | bibliographic data via Crossref; statement as in Yu Thm. 10/Thm. 1 | doi.org | $W\le2a^2\ln(1/a)$ |
| Chen et al. (2026); Ky–Tran (2026); Kramer–Saglam (2026); Javanmard–Woodruff (2026) | arXiv metadata (API) for 2609.24931v2, 2609.24184v1, 2611.05430v1, 2601.09679v1; content as summarized in Mahdavifar–Beirami Sec. I-A | arxiv.org | Cited only for the k=1 resolution and prior high-noise progress |
| Samorodnitsky (2016); Ordentlich–Shayevitz–Weinstein (2016); Pichler–Piantanida–Matz (2018); Huleihel–Ordentlich (2017); Hammons et al. (1994) | bibliographic data via Crossref | doi.org | Background citations only; not re-read in full in this pass |
| Chandar–Tchamkerten (2014) | not read directly; cited as in Mahdavifar–Beirami [27] (another source attempt read the author copy) | perso.telecom-paristech.fr | $k\ge11$ Hamming/Golay counterexamples |
| O'Donnell (2014) | textbook | — | Bonami–Beckner hypercontractivity (Ch. 9) |
| **Pass 2 re-reads (2026-12-14)** | | | |
| Fang–Huang (2026) | arXiv:2610.40486v1 PDF, full text read by the Pass-2 referee | arxiv.org | Lemma 2.3 ($\Phi(u)=u^2-1+\frac4\pi\cos\frac{\pi u}2-\frac2{3\pi}\cos^2\frac{\pi u}2\ge8(|u|-2)_+$, equality iff $|u|\in\{1,3,5\}$) is algebraically identical to the paper's Lemma 2; Lemma 2.4 is the $v=3$ case of Lemma 8; Conj. 3.1 and Questions 3.2–3.3 as quoted. Sec. 1 states that density $1/8$ and $1/16$ were open as of Oct. 29, 2026; no all-density statement. |
| Mahdavifar–Beirami (2026) | arXiv:2609.26444v2 PDF (re-read) | arxiv.org | Eq. (28) with $\rho=1-2p$; Conj. 13 ($2\le k\le7$, all $n$, all $p$); "A first target is $B(Q)\le7$"; Prop. 12 ($k\ge8$). No two- or three-bit theorem. |
| Dasari (2026) | Research Square v1 PDF (23 pp.), Crossref record (posted 2026-11-03) | researchsquare.com | $B(Q_{\rm lex})=7.0199613\ldots$, balanced $1837931/262144$, windows $0<\rho\le0.13$ and $0<\rho\le0.09$, WTA seven/eight transition; states the smallest violating budget is undetermined; no two- or three-bit result. |
| Yu (2025/2026) | arXiv:2504.02593v2 PDF (re-read) | arxiv.org | Thm. 6 $\chi$ with $T=0.21$; recomputed $\chi(1/8)=0.0505062$ and the crossover with $a^2+a/4$ at $a=0.08926$; Problem 2 ($W(1/8)$). |
| Yu–Tan (2019) | arXiv:1910.09416v1 PDF | arxiv.org | Improved LP bound $D\ge n/2-\varphi(a)$; states that optimality of subcubes at $a=1/8$ was unknown. Not cited (superseded by Yu 2025/26 in the comparison). |
| Henry (2026) | Zenodo record 10.5281/zenodo.25112641 (v1, Dec. 12, 2026), abstract and DataCite metadata only | zenodo.org | Claims a proof of Fang–Huang Conj. 3.1 (density 1/16). Unrefereed and unchecked; cited in Remark 2 only as an announcement. Contains no all-density bound. |
| Collé (web page) | fetched 2026-12-14 (updated 2026-11-29) | mathematics.distributed.systems | $\Lambda\le M/2$, equality iff codim-1/2, $M=4$ rigidity, ternary $3/2$; no three-bit bound, no $a^2+a/4$, no uniform-in-$n$ interval. |
| Chandar–Tchamkerten (2014) | author PDF (created Feb. 27, 2014) | perso.telecom-paristech.fr | Title/authors match; URL resolves (HTTP 200). |
| All DOIs in `references.bib` | Crossref API (DataCite for Zenodo), 2026-12-14 | api.crossref.org | Every DOI resolves; title, authors, venue, volume, issue, pages and year match each entry. All seven arXiv identifiers checked against the arXiv API (titles, authors, dates match). |

**Pass-2 novelty search (2026-12-14).** Read Fang–Huang v1 in full (their survey of the Ahlswede–Katona literature, refs. [1,6,8–13], incl. Kündgen 2002, Mounits 2008, Xia–Fu 1998, Yu–Tan 2019, Ajjanagadde 2020); Yu–Tan 2019 (Sec. III); Yu v2 (Sec. I, III); Dasari v1; Mahdavifar–Beirami v2; Collé's page; web searches (2026-12-14) for all-density / density-1/16 follow-ups of Fang–Huang and for two-/three-bit Courtade–Kumar results. Only follow-up found: Henry's Zenodo claim at density 1/16 (no all-density statement). Since Fang–Huang (Oct. 2026) state that density $1/8$ was open and Theorem 1 implies it, the inequality cannot predate Oct. 2026; no later all-density statement was found. Also checked that Theorem 1 is not a formal consequence of the one-coordinate recursion $W(a)\le((a_1-a_0)/2)^2+\frac12(W(a_0)+W(a_1))$: $a^2+a/4$ violates that recursion by $(a_1-a_0)^2/2$, so Yu's inductive scheme does not give it directly. Verdict: Theorem 1 and Corollary 1 are new as far as can be determined.

**Novelty search for Theorem 1 / Corollary 1.** Searched: Fang–Huang (2026) and its references; Yu (2025/2026) Sec. I and III (the full list of known level-one bounds); Fu–Wei–Yeung; Althöfer–Sillke; Mounits (2008); Kündgen (2002) (abstract); one general web search (2026-12-14) combining "level-1 Fourier weight", "all densities", "codimension three subcube" and "average distance 2^{n-3}", which returned only Yu and Fang–Huang among relevant hits. No statement of $W\le a^2+a/4$ for all densities, or of $\bar d\ge(n-1)/2-2^{n-3}/M$, was found. Fang–Huang prove only the density-$1/8$ case and pose the density-$1/16$ case as a conjecture.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafter)
- **Mathematical correctness:** The full verification record is above. Additional checks made while drafting:
  1. The four-bit and five-bit envelope lines were recomputed. In Remark 2 a first draft wrote $32\phi(s)^2=5.07$; the correct quantity is $32^2\phi(s)^2$. Fixed.
  2. The Gaussian discussion first said that Proposition 1 covers "$k\le4$". The proposition is stated for at most 16 cells, and the tangent argument does not transfer verbatim to 4 or 8 cells ($g$ decreases at $1/4$). Restricted to $k=4$.
  3. The heuristic statement that code-like quantizers "must" be non-diffuse was softened to an explicitly non-rigorous suggestion.
  4. Remark 1 originally said the three-bit inequality "may still hold" at $\rho=1$. It is trivially true there ($I=H(f(X))\le3$). Fixed.
  5. Lemma 7's algebra was re-derived (the dropped term $-4p_{--}d_2$ is nonpositive). In the local comparison, $j=2$ actually gives first-order term $-\rho^2d$ against $C/2$; the lemma states the weaker $-\rho^2d/2$, which is valid.
  6. The concavity of $\ln\cos(\pi\sqrt u)$ on $[0,1/4)$ is now justified (power series in $u$ with nonpositive coefficients).
  7. The certificate asserts were tightened to the constants printed in the paper (0.42 and 0.76).
- **Novelty & literature check:** As above. The prior-art table credits Fu–Wei–Yeung and Collé for $B\le2$, Fang–Huang for balanced three-bit, Dasari for seven bits, and Mahdavifar–Beirami for $k\ge8$.
- **Standalone & formatting check:** The abstract is one paragraph with 243 words and no displays, citations or refs. IEEEkeywords, `\thanks` metadata, date stamp, `\markboth` and `\hypersetup` are present, and the acknowledgment includes the Alphabet disclaimer. Every bib entry is cited and has IEEE abbreviations.
- **Build:** `python3 scripts/check_papers.py --compile courtade-kumar-multibit-fourier --strict-bib` passes for this slug: 0 errors, 0 warnings, 0 undefined references or citations, 0 overfull boxes. The remaining failures in that run belong to other manuscripts.

### Pass 2 (fresh-context adversarial referee, 2026-12-14)

The referee did not write the paper and re-derived every statement from the text before consulting the drafter's code.

**Checks (all passed unless stated).**
1. *Theorem 1, exhaustive test.* New C program `code/referee_exhaustive.c` enumerates **all** subsets of $\{-1,1\}^n$ for $n\le5$ ($2^{32}$ sets at $n=5$) with exact integer arithmetic: no violation; equality cases $4,20,56,120$ for $n=2,3,4,5$, which equals the number of codimension-2 plus codimension-3 subcubes, so the equality characterization holds exactly for $n\le5$. Simulated annealing (own code) for $n=6,7,8$ (200/100/50 restarts) never exceeded ratio $1$. The drafter's `sanity_checks.py` was rerun and agrees.
2. *Theorem 1, proof.* Re-derived line by line: Lemma 3 (Cauchy–Schwarz, equality via the coefficient argument), Lemma 4 (variable-threshold stop-loss; uses $t\ge0$ and symmetry), Lemma 5 (sub-Gaussian Jensen bound), Lemma 6 (rounding: cosine product, parity of half-integral coefficients, the classification of half-integral forms with squared norm $<3/2$, the $E_1/E_2$ factor-$1/2$ step), Lemma 7 (the quadratic identity and the dropped $-4p_{--}d_2$ term), Lemma 8 (the identity $\frac1\alpha\frac{\alpha^2v-1}8=\frac14-\frac{(v-3)^2}{32(v+1)}$), the Hölder case $v\ge4.74$ ($3+\sqrt3<4.74$), and the case $2<v<2.1$ (all constants recomputed: $e<0.021646$, $\kappa<1.3045$, $d\le0.02495$, $d(1+2\ln(2/d))<0.2437$). The Fang–Huang majorant was checked against the published v1 statement (identical after expanding $\cos^2$) and numerically on $[-12,12]$ (min gap $\approx-6\cdot10^{-18}$ at $u=1$, i.e.\ zero).
3. *Appendix A.* Re-derived the monotonicity facts ($k(t)$ decreasing; $v_s$ decreasing; $\min_q g$ nonincreasing in $p_{\rm ub}$, which is what makes the box bound valid even though $g(q_*)$ is not monotone in $p_{\rm ub}$), the unimodality of $g$ on $[q_*,1]$, the three concavity facts for $k_-=2$ (second derivative recomputed), and the $v=3$ equality argument. Wrote an independent double-precision re-implementation from the paper text with $10^{-12}$ conservative padding (`code/referee_boxes_float.py`): IIIa margins $1.536627\cdot10^{-6}$ and $1.525908\cdot10^{-6}$ (these equal the bonus at $v=2.986$ and $3.014$, so $\Delta\ge0$ on those boxes); IIIb ($k_-=2$, $240\times100$) margin $3.434303\cdot10^{-5}$, matching the drafter's interval certificate to 7 digits. A $60\times120$ grid gives a *negative* lower bound in this implementation, so the refinement is necessary; the paper uses the fine grid. The margin $1.52\cdot10^{-6}$ exceeds $\delta=20/4096^2=1.1921\cdot10^{-6}$. Nelder–Mead minimization of $\mathcal M$ over $m\in[-1,1]^n$, $n\le7$, found no negative value (minimum $0$ at the codimension-3 configuration). The drafter's certificate was rerun (20 s) and reproduces its recorded output.
4. *Information-theoretic reduction.* Conventions are consistent: $\rho=1-2p=\mathbb E[X_iY_i]$ throughout, matching Mahdavifar–Beirami eq. (28). Re-derived Lemma 1 (posterior $=T_\rho\mathbf 1_{A_u}$; subcube score $bjC$), Lemma 9(a) (chain rule, $Y_i\perp Y_{<i}\mid X_{<i}$, $C(\rho t)\le\rho^2C(t)$), 9(b) (all Hölder/hypercontractivity constants; the remainder is uniform in $n$ because only $\|F^{>1}\|_2\le\sqrt a$ and the $(2,4)$-hypercontractive constant enter), 9(c) (the decomposition $J(A)-J(B)=\mathbb E[HT_\rho\ln(Q/b)]+aD$, the identity $\rho\,{\rm atanh}\rho-C=-\frac12\ln(1-\rho^2)$, the first-order terms for $j=1,2,3$, the $\chi^2$ bound with $|\widehat K(i)|\le2d$). Theorems 2, 3 and Lemma 10: every case and constant recomputed ($0.002-6/64^2>1/4000$; $\Gamma_{\le2}<0.4193$; $\Gamma_3<0.7547$; $\Delta_0<0.0047$; $q>0.866$; $v<3.016$; $d<0.029a$; the window $[0.12413,0.12588]$; case (iv) gap $1.26\cdot10^{-4}$). The empty-cell, $a\ge1/4$ and equality cases are complete.
5. *Proposition 1.* Re-derived $g''=2\mu^{-3}[(I-\mu I')^2-\mu^2]$, $I'=s$, the sign analysis of $u(s)$, and the tangent-line argument (including $\ell(0)\ge0$ and empty cells). Independent float values: $16g(1/16)=3.8720130\ldots$, so $<3.8721$ is correctly rounded up; slope $2.1655$, $\ell(1/2)=1.1894>1/\pi$; second differences of $g$ negative on $(0,1/2]$. Remark 2: $32^2\phi(s)^2=5.072454$.
6. *Remarks 1 and 3, Table II and Sec. I numbers.* $(16/3)^3>2^7$; the seven-bit window inequality; crossover with Chang at $a=0.050143$ and with Yu's $\chi$ at $a=0.089262$ (recomputed from Yu's definition with $T=0.21$, $w=1.36971$); $\chi(1/8)=0.0505062$. The Hölder/Gaussian-moment value is $\min_q(\mathbb E|Z|^q/2)^{2/q}8^{2/q}=3.417536\ldots$ at $q\approx3.37$.
7. *Attribution.* Dasari's values and window ($B=7.01996\ldots$, $\rho\le0.13$, $n=14$) confirmed in the v1 PDF; Mahdavifar–Beirami Conj. 13 and the "first target" quote confirmed; Collé's page confirmed to contain $B\le2$ with rigidity but no three-bit result.
8. *Bibliography.* Every DOI and arXiv identifier verified (see the Primary-Source Log). Added `month = sep` to Yu (v2 date). Added Henry (2026) for the density-1/16 announcement.

**Defects found and fixed in `main.tex`.**
1. Contributions, item 1 said that $a^2+a/4$ "is the line through $(\frac14,\frac18)$ and $(\frac18,\frac3{64})$ of the graph of $a\mapsto W$"; it is a parabola in that plane. Rewritten as the line $W/a\le a+\frac14$ through $(\frac14,\frac12)$ and $(\frac18,\frac38)$ in the $(a,W/a)$ plane; Remark 2 clarified the same way.
2. Sec. I-B quoted the Hölder/Gaussian-moment bound as $B\le3.4175$; the value is $3.41754\ldots$, so an upper bound must read $3.4176$ (fixed, with the optimizing $q$).
3. Appendix A, case $k_-=0$: "$\Delta>0$" is false at $\bar q=1$ (three coordinates with $|w_i|=1$ give $\Delta\ge0$ only). Changed to $\Delta\ge0$; the conclusion $\mathcal M>0.0059$ is unaffected (it comes from the bonus).
4. Appendix A and Lemma 10 invoked "AM–GM" for $\prod_i(1-q_i)\le(1-\bar q)^r$; now stated explicitly as superadditivity of the geometric mean, with the intermediate bound $((1-\bar q)/2)^{r/2}$.
5. Remark 2 now notes the unrefereed density-1/16 announcement (Henry, Zenodo, Dec. 2026), flagged as unchecked, and the explicit $n=19$ density-$1/32$ example quoted by Fang–Huang.
No theorem was dropped or demoted; no mathematical error affecting a stated result was found.

**Pass-2 referee scores (own, independent).**
- Correctness & Rigor: `4/5`. Every argument checks, the numerics reproduce independently, and the equality characterization is confirmed exhaustively for $n\le5$. Capped at 4 by the Lean gate; the box certificate has small margins ($1.5\cdot10^{-6}$ near $v=3$).
- Originality & Technical Novelty: `3/5`. The density-free inequality and the sharp average-distance bound at two code sizes are new as far as a careful search shows. The technique is a natural but non-obvious extension of Fang–Huang (variable threshold, exact bonus, Fourier rounding near the second extremizer). The three-bit coefficient bound $B\le3$ for unbalanced quantizers is new; $B\le2$ and the seven-bit example are not.
- Significance & Scope: `3/5`. A clean combinatorial inequality and the first all-$f$, all-$n$ statements for $k=2,3$ in the multibit problem. But they are high-noise only with tiny constants, the inequality is nontrivial only for $a\in(0.050,0.25)$, and the threshold question is untouched at intermediate noise.
- Clarity, Conciseness & Exposition: `3/5`. Well organized, with honest limitations and prior-art tables. Sections III-B, IV and Appendix A are dense and constant-heavy.
- Category: **Note** (all axes $\ge3$; below Full Paper on Novelty, Significance and Exposition). `editorial_status` stays `major-update` pending Lean.

**Strongest Case for Rejection (Pass 2, referee's own).** (a) The only sharp new information is at the two densities $1/8$ (Fang–Huang) and $1/4$ (Fu–Wei–Yeung). In between, the inequality interpolates two known extremal points by a line in $W/a$ that is not the true profile. Its proof near $v=3$ is Fang–Huang's Lemma 2.4 after rescaling, and the remaining range relies on a computer-assisted box certificate with margins of order $10^{-6}$. A combinatorics referee may call this incremental. (b) The information-theoretic theorems are perturbative: for each fixed quantizer, $B\le k$ plus the known expansion already gives optimality near $p=\frac12$, and the added uniformity comes with constants ($\rho\le1/4096$) that are far from any natural scale. Remark 1 shows the method cannot go further. (c) Nothing is machine-checked yet, and the proof chain is long (11 lemmas, 3 theorems). *Why not fatal for a Note:* (a) a sharp, density-free inequality with a two-point equality characterization and a new sharp average-distance corollary is a legitimate Note-level contribution; and the $(v+1)/2$ threshold together with the bonus identity is what makes the unbalanced three-bit bound possible. (b) Uniformity in $n$ is exactly what fixed-$f$ expansions cannot give, and the known counterexamples live in growing $n$. (c) Every finite step is reproducible, and two independent implementations agree.

**Build (Pass 2).** `python3 scripts/check_papers.py --compile courtade-kumar-multibit-fourier --strict-bib`: `Checked 138 manuscripts: 0 error(s), 0 warning(s).` `main.pdf` and `labels.json` were regenerated.

## Known Limitations / Fatal Weaknesses (if any)

- High-noise only, with very small explicit constants. The cell-by-cell method cannot reach $\rho=1$ (Remark 1).
- Theorem 1 relies on a computer-assisted case analysis with small certified margins ($\approx1.5\cdot10^{-6}$ near $v=3$, $3.4\cdot10^{-5}$ near $v=2.1$).
- The two-bit coefficient bound and the seven-bit violation are prior work; the paper's multibit novelty is the three-bit coefficient bound and the dimension-free uniformity.
- No Lean formalization.

## Concrete Next Steps

1. ~~Pass 2~~ Done 2026-12-14 (no mathematical error; wording fixes only).
2. Lean 4 formalization, starting with the purely combinatorial statements (Lemmas 3, 4, 7, Corollaries 1–2 given Theorem 1). Then the analytic pieces, or a coordinator decision to accept the certified-numeric rows.
3. Coordinator: run `python3 build.py` (the slug is already registered in `PAPER_PROBLEMS`).
4. Optional: try to improve $\rho_0$ (e.g., sharper fourth-moment constants) and to prove the four-bit stop-loss inequality $\mathbb E[(|S|-\frac{v+2}2)_+]\le\frac18$, which would give $B\le4$ for all four-bit quantizers.
