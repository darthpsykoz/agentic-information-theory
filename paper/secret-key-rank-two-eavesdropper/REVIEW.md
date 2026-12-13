---
paper: secret-key-rank-two-eavesdropper
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: security-privacy
review_rounds: 1
last_reviewed: 2026-12-12
verdict_summary: "Pass-0/1 draft (drafted before Lean per project decision). Exact decidable zero-vs-positive secret-key-capacity test when Eve's channel has rank <= 2 (all binary Eve), with S=0 iff B_1=0 iff a binary less-noisy decoupling certificate exists; non-activation S(P(x)Q)=S(Q) answering the PGR activation question for their source and family; exact PGR-family threshold eps=4delta(1-delta); three-bit binary-Eve bound-information source. Drafting agent re-derived every step and found no mathematical gap, but only Props. 3 and 5 are Lean-backed; held at major-update."
next_steps: "BLOCKING: (1) Lean formalization of every NONE row in the ledger below (main blockers: Theorem 1 necessity algebra Steps 1-5, the scalar-concavity less-noisy certificate Step 6, the support-restricted comparison Lemma 1 with tensorization, the GGK-positivity transfer Lemma 5 and the GGK Thm 3/Cor 1 interface for Prop. 1, non-activation Theorem 2, and Props. 2 and 4 for the three-bit source); promotion requires Lean (or certified numerics) for every NONE row. (2) Fresh-context adversarial referee pass (Pass 2). (3) Inspect Gohari-Anantharam 2010 journal text for S <= B_1 (currently taken from the GGK eq. (31) restatement) and check whether PGR has appeared in Phys. Rev. Lett. (OpenAlex lists a 2026 PRL record, DOI 10.1103/7b2s-gxy3, volume unknown) and update the citation if so. (4) Coordinator: confirm BinaryEveIntrinsic.lean is in the default build target, re-run kernel checks, register slug in build.py."
tags: [secret-key-agreement, public-discussion, bound-information, less-noisy-order, intrinsic-information, zero-rate-test, activation]
---

# Peer Review & Editorial Ledger: `secret-key-rank-two-eavesdropper`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Drafted before Lean formalization by project decision; promotion is blocked on the Lean work queue below.
- **Preprint category:** `Full-Paper Preprint` (target). Justification by contribution depth: the paper gives (a) a general necessary condition for zero capacity valid for all finite sources, (b) an exact decidable characterization of the zero set of the two-way secret-key capacity on an infinite natural class (rank-two eavesdropper channels, containing all binary eavesdroppers, Maurer–Wolf Scenario 1, the PGR source and family), together with tightness of the Gohari–Anantharam bound B_1 at zero on that class, (c) a non-activation theorem answering an open question of PGR, and (d) sharp examples (exact PGR-family threshold, three-bit bound information). This is a cohesive set of analytical advances with a reusable proof architecture (weak-bias expansion of the GGK one-copy test plus a 2x2-minor rigidity argument). It is borderline Note if a referee judges the rank-two class too narrow (see Strongest Case for Rejection).
- **Self-assessed four-axis scores (drafting agent, not a referee):**
  - **Correctness & Rigor:** `3/5` as it stands (proofs complete on paper and re-derived line by line by the drafting agent; independent referee report on the underlying attempt confirmed all four claims; but only Props. 3 and 5 are Lean-backed, so the 5/5 bar is not met).
  - **Originality & Technical Novelty:** `4/5`.
  - **Significance & Scope:** `4/5` (borderline 3–4).
  - **Clarity, Conciseness & Exposition:** `4/5` (roadmap before the proof, routine operational lemmas in Appendices A–B, PGR constants in Appendix C; 20 single-column pages).
- **Standalone compliance:** zero repository/catalog leakage checked by `check_papers.py` patterns and by reading; abstract 247 words, one paragraph, no equations/citations; `IEEEkeywords` present; `\thanks` and Acknowledgment adapted to state honestly that only two propositions are Lean-verified.
- **Build check:** `python3 scripts/check_papers.py --compile secret-key-rank-two-eavesdropper` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes, 0 uncited BibTeX entries (see Round 1).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Narrow class.** Rank two means Eve effectively sees one noisy latent bit (every rank-<=2 channel factors through a binary latent variable whose two extreme rows are the channel rows at the extreme scores). Most interesting eavesdroppers (erasure of the full pair, larger alphabets) have higher rank and are untouched. *Response:* the class is exactly where bound information has so far been exhibited, it contains every binary eavesdropper and Maurer–Wolf Scenario 1, and before this paper no decidable zero-rate criterion existed for any infinite class beyond GGK's erasure/binary case. Not fatal, but it is the main reason Significance is 4 rather than 5.
- **Standard tools.** Both directions use published tools (GGK Thm. 3, Cor. 1, Prop. 1). *Response:* the new parts are the second-order weak-bias expansion that converts the one-copy test into the quadratic family (1), the rank-two rigidity argument (row/column-space inclusion plus the 2x2-minor functional B) that forces the certificate, and the scalar-concavity reduction of the less-noisy comparison. None of these appear in GGK or PGR.
- **Capacity values unknown.** The paper only decides zero versus positive. *Response:* stated candidly in Sections I and VII.
- **Dependence on an unrefereed preprint.** The bound-information context and the activation question come from PGR (arXiv v2, possibly now in PRL). *Response:* no proof depends on PGR; Theorem 1 re-proves the zero-rate half of PGR Theorem 1 independently. The three-bit example's intrinsic-information bound is self-contained (and Lean-verified).
- **Incrementality of the example.** The three-bit source "only" reduces Eve's alphabet from three to two. *Response:* agreed it is secondary; it is presented as an example, and its main value is illustrating the degradation-versus-dominance mechanism (Eve's posterior mean is confined to [-1/2,1], the product point is -3/5).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

All Lean declarations below are in namespace `InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion` or `InfoTheory.Solutions.IntrinsicVsSecretKeyGap`. Files read by the drafting agent (no Lean was run for this draft): `lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussion.lean`, `lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussionSupport/BinaryEveIntrinsic.lean`, `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean` (statement lines), `lean/InfoTheory/Core/SecurityStats.lean` (definitions `intrinsicInfo`, `secretKeyCapacity`), `lean/InfoTheory/Problems/SecretKeyCapacityPublicDiscussion.lean` (definition `gohariAnantharamBound`), `lean/InfoTheory/Core/Entropy.lean` (`condMutualInfo`, bits).

| Stated result in `main.tex` | Backing Lean declaration / certified script / citation | Verdict |
|---|---|---|
| Eq. (2) classical bounds | Maurer–Wolf 1999 Th. 1 (lower), Maurer 1993 Th. 2 (upper); the case I(X;Y)=0 reproved in App. B | `CITED` |
| Definition 1 (less-noisy on a support) | definition | — |
| Lemma 1 (comparison, support-restricted GGK Prop. 1) | GGK Prop. 1 is `CITED` for the all-input version; the support-restricted form and the decoupled-source bound are proved in App. B. Lean has only the PGR-specific instance (`InfoTheory.Solutions.IntrinsicVsSecretKeyGap.ivsk_less_noisy`, `ivsk_converse`, `ivsk_secretKeyCapacity_eq_zero`). | `NONE` |
| Lemma 2 (GGK Th. 3, filtering) | Gohari–Günlü–Kramer 2020 Th. 3 | `CITED` |
| Lemma 3 (GGK Cor. 1, one-copy test) | Gohari–Günlü–Kramer 2020 Cor. 1, eq. (44) | `CITED` |
| Proposition 1 (weak-bias necessary condition, all sources) | — | `NONE` |
| Lemma 4 (posterior line) | — | `NONE` |
| Theorem 1 (exact rank-two test; (i)–(vi) equivalent) | — ; (vi)⇒(i) uses S ≤ B_1 (Gohari–Anantharam 2010 via GGK eq. (31), `CITED`) | `NONE` |
| Remark 1 (rank one) | uses Eq. (2) | (remark) |
| Corollary 1 (two posteriors, affine test) | — | `NONE` |
| Theorem 2 (non-activation) | — | `NONE` |
| Corollary 2 (latent-bit sources; PGR-family threshold; satellite consistency) | — | `NONE` |
| Proposition 2 (three-bit source has S=0; certificate ±3/5) | logical part `NONE`; exact rational arithmetic (slices, κ=9/25, λ=0, scores ±25/39, margin 8/325, product certificate) is `NUMERIC`: `attempts/secret-key-capacity-public-discussion/code/rank_two_referee.py` part (a), Python `fractions` | `NONE` (+`NUMERIC` arithmetic) |
| Proposition 3 (three-bit source: I(X;Y↓Z) ≥ 1/(45000 ln 2) bits) | `InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEve_intrinsicInfo_ge` (statement `1 / (45000 * Real.log 2) ≤ intrinsicInfo binaryEveSource`), with `binaryEve_tv_ge` (TV ≥ 1/300 for every finite-output degradation) and `binaryEveSource_full_support`; source slices `(1/900)[[106,144],[144,206]]`, `(1/900)[[128,72],[72,28]]` match eq. (15) in sign order (+,−) (checked by hand). Lean's `intrinsicInfo` = inf over finite-output DMCs of `condMutualInfo` in bits = paper's definition. Module ends with a `run_cmd` standard-axiom guard; build + kernel replay reported passing on 2026-12-12 in the codex attempt (not re-run here). | `MATCH` |
| Proposition 4 (three-bit source: U_GA ≥ 1/(450000 ln 2)) | — (the PGR analogue's private helper lemmas in `SecretKeyCapacityPublicDiscussion.lean` — `tvDistance_condIndep_comparison`, `cost_ge_of_condIndep`, `pgr_auxiliary_cost_ge` — can be ported with `binaryEve_tv_ge` in place of `ivsk_tv_bound`) | `NONE` |
| Lemma 5 (GGK-sense positivity ⇒ positivity, App. A) | — | `NONE` |
| App. B (tensorization, comparison, decoupled sources) | proof of Lemma 1 | `NONE` |
| Proposition 5 (PGR source: TV ≥ 1/108; I↓ ≥ 1/(5832 ln 2); U_GA ≥ 1/(58320 ln 2)) | `InfoTheory.Solutions.IntrinsicVsSecretKeyGap.ivsk_tv_bound`, `ivsk_intrinsicInfo_ge`, `InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.pgr_bound_ge`; Lean's `gohariAnantharamBound` is the two-auxiliary form inf_U [I(X;Y↓ZU)+I(U;XY|Z)], identical to the first expression in eq. (5). | `MATCH` |
| App. C text: PGR source has S=0 | PGR Th. 1 (`CITED`); Lean cross-check `ivsk_secretKeyCapacity_eq_zero` uses Core's `secretKeyCapacity` (rate log|K|/n, combined criterion log|K| − H(K_A|Z^n,T) ≤ nε), which differs in form from eq. (1) | `CITED` |

**Counts (numbered results and cited tools):** `MATCH` 2 (Props. 3, 5); `CITED` 3 (Eq. (2), Lemmas 2, 3) plus S ≤ B_1 inside Theorem 1; `NUMERIC` 1 (arithmetic part of Prop. 2); `NONE` 10 (Prop. 1, Lemma 1, Lemma 4, Theorem 1, Corollary 1, Theorem 2, Corollary 2, Prop. 2 logic, Prop. 4, Lemma 5).

**Lean work queue (every `NONE` row; promotion requires all):**
1. Lemma 4 + Theorem 1 Steps 1–5 (pure linear algebra: affine posterior line, C = κab^T from the quadratic inequality, row/column-space inclusion, B(UHV^T) = det H · B(UV^T), κ' = κ/Δ(v), continuity onto I).
2. Theorem 1 Step 6: product points P+αD, P+βD and the scalar concavity G'' = −(F − κ/Δ)/ln 2 ⇒ less-noisy on the support (generalizes the PGR-specific `ivsk_less_noisy`).
3. Lemma 1 (support-restricted comparison with tensorization) and the decoupled-source bound in Core's operational model; reuse the `ivsk_converse` infrastructure.
4. Proposition 1 and Lemma 5: require formal GGK Cor. 1 / Th. 3 achievability (or a black-box hypothesis clearly labelled) plus the one-way lower bound of Maurer–Wolf Th. 1 in Core. This is the heaviest item and the blocker for stating Theorem 1 as an equivalence in Lean; until then the necessity direction can be formalized conditionally on the GGK results.
5. Theorem 2 (non-activation): product less-noisy argument plus the public simulation of P_J.
6. Corollaries 1–2, Proposition 2 (S=0 for the three-bit source via the certificate ±3/5; feasible by adapting the PGR `ZeroRate` infrastructure), Proposition 4 (port of `pgr_bound_ge`).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Theorems / equations checked |
|---|---|---|---|
| Gohari, Günlü, Kramer (2020) | arXiv:1709.05174v7 (22 Jul 2020), the author version of IEEE T-IT 66(10):6303–6323, Oct. 2020 (journal record confirmed via OpenAlex/arXiv; journal PDF not inspected) | https://arxiv.org/pdf/1709.05174 | eqs. (1)–(4) model; Def. 5 (q ≼ p); Th. 1 (Orlitsky–Wigderson) and Remark 1 (non-computability); eq. (31) B_1; Th. 3; Th. 4 and eq. (43); Cor. 1 eq. (44); Th. 5 (erasure, binary X or Y); App. A Prop. 1 and its Proof 2 |
| Pauwels, Gisin, Renner (2026) | arXiv:2607.25838v2 (8 Sep 2026), unrefereed preprint; OpenAlex lists a 2026 Phys. Rev. Lett. record (DOI 10.1103/7b2s-gxy3, no volume) — not inspected | https://arxiv.org/pdf/2607.25838v2 | Table I source and slices; Th. 1; Outlook (less-noisy intrinsic information, activation question); App. A conventions; App. B Def. B.1; App. C Lemma C.1, Prop. C.2; App. G family (G.1)–(G.8) |
| Maurer (1993) | IEEE T-IT 39(3):733–742, May 1993 (published version, author-hosted) | https://crypto.ethz.ch/publications/files/Maurer93a.pdf | Th. 1 and proof (conditional MI non-increase under public discussion, eq. (13)); Def. 2; Th. 2; Th. 3 |
| Maurer, Wolf (1999) | IEEE T-IT 45(2):499–514, Mar. 1999 (published version, author-hosted) | https://crypto.ethz.ch/publications/files/MauWol99a.pdf | Def. 1 (strong secrecy, uniformity, all sufficiently large N); Th. 1 (one-way lower bound); Def. 2 and Th. 2 (intrinsic information); Conjecture 1; Scenario 1 and Th. 7 |
| Maurer, Wolf (2000) | EUROCRYPT 2000, LNCS 1807, pp. 351–368 (author-hosted) | https://crypto.ethz.ch/publications/files/MauWol00b.pdf | Abstract and §1 only (weak and strong secrecy give equal rates); text extraction failed beyond page images of pp. 1–2 |
| Gohari, Anantharam (2010) | **Not inspected** (paywalled; no open copy found via OpenAlex). Bound B_1 and S ≤ B_1 taken from the GGK restatement, eq. (31). | DOI 10.1109/TIT.2010.2050832 | — (non-blocking per §1.3, but listed in next_steps) |
| Gohari, Anantharam (2008) | ISIT 2008 paper, author-hosted | https://people.eecs.berkeley.edu/~ananth/2008+/ISIT2008_ag.pdf | Th. 6, Th. 7 (channel-model entropy-penalty form inf_J [I(X;Y|J)+I(XY;J|Z)]); pages 742–746 confirmed via OpenAlex |
| Ribeiro (2017) | ETH Zürich MSc thesis, Nov. 2017 | https://jmlribeiro.github.io/msc-thesis-eth.pdf | §4.2, GA(X;Y|Z) definition and Th. 4.19 (GA = 0 iff I↓ = 0) |
| Khesin, Tung, Vedula (2023) | arXiv:2308.09031v2, abstract only | https://arxiv.org/abs/2308.09031 | reduced intrinsic information vanishes iff intrinsic information vanishes |
| Renner, Wolf (2003) | EUROCRYPT 2003 author version, first page | https://crypto.ethz.ch/publications/files/RenWol03.pdf | reduced intrinsic information (cited only as a refinement of I↓) |
| Prettico, Acín (2013) | arXiv:1203.1445v1 abstract; journal record QIC 13(3&4):245–265 via OpenAlex | https://arxiv.org/abs/1203.1445 | activation question for bipartite classical resources |
| Gisin, Wolf (2000) | **Not inspected**; bibliographic data via OpenAlex; cited only for the term "bound information" as attributed by PGR and Maurer–Wolf | DOI 10.1007/3-540-44598-6_30 | — |
| Körner, Marton (1977) | **Not inspected** (cited for the definition of the less-noisy order, as in PGR [28]); definition checked in El Gamal–Kim notes | — | — |
| El Gamal, Kim (2010) | arXiv:1001.3404v1 lecture notes (local copy `~/Downloads/1001.3404v1.pdf`) | arXiv:1001.3404 | less-noisy DM-BC definition; Csiszár sum identity |
| Ahlswede, Csiszár (1993) | Author-hosted PDF downloaded but text extraction failed; cited only for introducing the model (journal record via OpenAlex) | https://www.math.uni-bielefeld.de/ahlswede/homepage/public/79.pdf | — |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting agent, Pass 0/1)
- **Sources of the mathematics:** the rank-two test, non-activation and three-bit example come from the codex attempt `2026-12-12-codex-parallel-r1-c.md`, independently confirmed by the referee report `2026-12-12-claude-opus-5-5-referee-rank-two-test.md`; the latent-bit symmetric threshold generalizes `2026-12-03-codex-attack-public-discussion.md`; the PGR constants come from `2026-12-02-codex-solve-first.md` and the existing Lean solutions.
- **Mathematical correctness (re-derived by the drafting agent):**
  - Prop. 1: explicit second-order bound with constant, using √(1+x) ≥ 1 + x/2 − x²/2 for x ≥ −1 (proved in text) and |x_z| ≤ 7ε²; equivalence of (44) with the exponentiated form checked; local randomization within GGK's model; Theorem 3 applied with a = l/M, b = r.
  - Theorem 1 Steps 1–7 rechecked, including: denominators 1+t_z v > 0 on the open interval (argument added); μ'_z > 0 under tilts; D' = L(D − vP)R/M; the row-space argument with r = 1; h11 = 0, h21 = h12 = 1 from row/column sums; the 2x2-minor identity (each minor of UHV^T is det H times that of UV^T, stated without appeal to Cauchy–Binet); determinants κ and −Δ(v); continuity onto I; factorization Δ = (1+αv)(1+βv); nonnegativity of P + jD on the closure; the two-point identity Σ π_j j²/(1+jv) = κ/Δ(v); concavity on the closed interval by continuity.
  - Corollary 1: quadratic cancellation verified. Example: A(v) = (7−9v)/50, min 8/325 at 25/39; certificate (0.6,0.4)⊗(0.6,0.4) matches the referee script output.
  - Corollary 2: scores (±(m+b)/(1+c), ±(m−b)/(1−c)) and u* ≤ 1 from nonnegativity; Jensen step; PGR-family matching m = b = d, c = 2d−1 = (1−2t)², κ = (1−2δ)², s = 1−ε; satellite case κ = 1.
  - Prop. 3: det(P + rD) = (9/25 − r²)/36; TV of a 2x2 law from its marginal product = 2|det|; averaging bound 3/50; Pinsker/Jensen constant 1/(45000 ln 2).
  - Prop. 4: TV(Â, Â') ≤ 2TV(A, A') for common Z̄-marginal (factor-by-factor expansion); triangle inequality x + 3t; (x+3t)² ≤ 10(x²+t²); constant 2/(10·300² ln 2) = 1/(450000 ln 2).
  - Lemma 5: Fano with h(δ), δ ≤ 1/2; G ≥ nθ; composition with the Maurer–Wolf one-way protocol; leftover samples independent.
  - App. B: Csiszár sum identity tensorization on Ω^n; factorization given the transcript; Maurer's conditional-MI induction with private randomness absorbed into X', Y'; rate bound (2ε + 1/n)/(1−ε).
- **Gaps found and fixed while drafting:**
  1. The codex attempt applied GGK's results without addressing the different quantifiers in GGK's definition ("there is an (n, δ) code") versus the standard "all sufficiently large n" definition; Lemma 5 (App. A) now transfers GGK-sense positivity, with Fano using h(δ) so that small n is harmless.
  2. GGK Prop. 1 is stated for less-noisy over all inputs; the certificate is only less noisy on supp P_XY. App. B proves the support-restricted version (as GGK's own Proof 2 implicitly does).
  3. Uniformity is needed in the definition for the zero-rate converse (otherwise Fano's ε log|K| term is uncontrolled); the definition includes it, and the achievability side uses Maurer–Wolf's stronger definition.
  4. A first draft of the PGR appendix gave an incorrect per-slice formula; replaced by the Lean-verified bound ((w0+w1)/2 + w⊥ − (5/6)|w0 − w1|)/18 on the ℓ1 distance (lemma `ivsk_slice_real`). The drafting agent did not re-derive this determinant inequality by hand; it rests on Lean.
  5. Removed an unsupported claim that GGK Sec. III shows the one-copy test failing at positive rate; Remark 2 now only contrasts with GGK Th. 4's n-letter form.
  6. PGR-family statement corrected: PGR state bound information for 2δ < ε ≤ 4δ(1−δ); their argument gives S = 0 for all ε ≤ 4δ(1−δ); the new part is S > 0 for ε > 4δ(1−δ).
- **Novelty & literature check:** GGK (full), PGR (main text and Apps. A–C, G), Maurer–Wolf 1999, Ribeiro Th. 4.19, KTV and Prettico–Acín abstracts; arXiv API searches (2026-12-12) for "bound information", "secret key" AND "less noisy", "secret-key rate" AND zero AND eavesdropper, title "secret key" AND "positive" returned nothing overlapping. The referee report's earlier searches (dit PR #262 implements PGR's less-noisy intrinsic information numerically; no theorem) are concordant. No prior rank-two/binary-Eve decidable criterion, non-activation theorem, or binary-Eve bound-information source found. This does not establish priority; a check of the GGK/PGR authors' latest work before submission is advised.
- **Standalone & formatting check:** no repository leakage (no repo paths, Lean module names, agents or attempts in `main.tex`/`references.bib`); one brief verification remark (Remark 3); IEEEtran 12pt onecolumn, no amsthm; `\thanks` and Acknowledgment follow the exemplar pattern (`paper/wiretap-feedback-disproof/`) but are reworded honestly because most results are not yet Lean-verified; date line `Draft of December 12, 2026`.

## Known Limitations / Open Issues for the Fresh Referee

- Verify the interpretation of GGK's notion of "achievable" (rate exactly R vs. at least R) used in Lemma 5; the lemma assumes the weaker reading H(K_A) ≥ nR.
- Verify that GGK Th. 3 and Cor. 1 are proved in a model allowing stochastic encoders (their model does, eqs. (1)–(4)), as used in Prop. 1's local-randomization step.
- Check the claim in Section VII that Step 1 fails in rank ≥ 3 is described accurately (it is a statement about this proof, not an impossibility result).
- The determinant inequality behind Prop. 5's per-slice bound is taken from the Lean lemma, not re-derived in the text.
- The paper's definition (1) differs in form from Core's `secretKeyCapacity` (rate log|K|/n with combined criterion); the PGR S = 0 cross-check is therefore labelled `CITED`, not `MATCH`. Future Lean work for Theorems 1–2 should either adopt Core's definition or prove the equivalence.

## Concrete Next Steps

1. Lean work queue items 1–6 above (all `NONE` rows).
2. Fresh-context adversarial referee pass (Pass 2) scoring the four axes.
3. Inspect Gohari–Anantharam 2010 and the possible PRL version of PGR; update citations.
4. Coordinator re-verification of every Lean module (`lake build`, kernel replay, `#print axioms`), slug registration, and `python3 scripts/stamp_paper_dates.py --check`.
