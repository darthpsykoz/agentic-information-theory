---
paper: random-insertion-iid-suboptimality
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
paper_type: note
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Note on the binary random insertion channel. A fresh-context Pass-2 referee re-derived every proof and found no mathematical error: exponential localization and real analyticity of the fair-input rate (Theorem 1), strict suboptimality of fair i.i.d. input at every interior p with delta = p^2 q^4/(144 ln 2) (Theorem 2, Lemma 5), the certified constants of Table II, and the enclosure 0.3361 <= I_U(1/2) <= 0.3505 (Proposition 1) were all reproduced by independent code. Fixes were limited to precision of statements (analytic-continuation domain, Kanoria-Montanari attribution). Pass-2 scores 4/3/3/4: a Note, qualitative headline, Lean pending."
next_steps: "(1) Blocking for t-it-ready: Lean 4 formalization of Lemmas 1-5 and Theorems 1-2 (good first targets: forest lemma and flip invariance of Lemma 4, the chi^2 identity, strong concavity, the three-site pairing), or an explicit coordinator decision on how the Lean gate applies to these analytic arguments. (2) Coordinator: register the slug in build.py PAPER_PROBLEMS (problem random-insertion-channel) if not yet done, and run stamp_paper_dates.py --check. (3) Optional: check theorem numbering of the published IEEE T-IT version of Tegin-Duman against arXiv v4; optionally restate Proposition 1 with the m = 13 bracket [0.3363, 0.3480] after a second implementation reproduces it."
tags: [insertion-channel, synchronization-channels, channel-capacity, iid-input, analyticity, mutual-information-rate, certified-numerics]
---

# Peer Review & Editorial Ledger: `random-insertion-iid-suboptimality`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafting) and Pass 2 (fresh-context adversarial referee) are complete. Pass 2 found no mathematical error. The remaining blocker is the Lean gate.
- **Preprint category:** Note Preprint. The contribution is focused: two structural theorems about one benchmark input on one channel, plus a certified enclosure. Theorem 2 is qualitative, with a certified gap of about 2^-10^7. It does not move any numerical capacity bound. The coupling-and-flip localization technique (Lemmas 3-4) could be reused, but it is not developed into a general theory here, so a Full Paper rating is not justified.
- **4-Axis *IEEE T-IT* Referee Scores (Pass-2 independent referee; the Pass-1 self-scores were also 4/3/3/4):**
  - **Correctness & Rigor: 4/5.** I re-derived every numbered result line by line (see Pass 2 below) and found no gap. Proposition 1, Table II, Lemma 5 and its internal pairing bound, and Step 5 of Lemma 4 were reproduced with my own exact/ball-arithmetic code. Capped at 4 because nothing is formalized in Lean (§1.6).
  - **Originality & Technical Novelty: 3/5.** My own search (below) found no prior proof, for any synchronization channel, of strict suboptimality of uniform i.i.d. input at every interior parameter, nor of analyticity of an i.i.d. information rate. The prior strict-suboptimality results are endpoint ones (Kanoria–Montanari Thm. 6.1 for d → 0, which covers all first-order Markov inputs; Drmota–Szpankowski–Viswanathan Thm. 3 for d → 1). Tegin–Duman stop at O(p^{3/2-ε}) and make no suboptimality claim. Han–Marcus does not apply: the fair-input rate is an alignment (pair-HMM) entropy, not the entropy rate of a finite-state HMM. The tools are elementary but, as far as I can tell, new in this setting.
  - **Significance & Scope: 3/5 (borderline).** Theorem 2 is purely qualitative (gap 2^-10,611,047 at p = 1/2). What lifts it to 3 for a Note: it settles a clean qualitative question at every interior p, the localization of Theorem 1 is effective at p = 1/2 and yields the first rigorous two-sided enclosure of the benchmark rate, and the argument plausibly transfers to the deletion channel (open problem (iv)). A 2 would be defensible; I do not give it, because the paper frames the result candidly and the question had no prior answer at any interior parameter for this channel.
  - **Clarity, Conciseness & Exposition: 4/5.** Section I answers the four positioning questions with a comparison table; the barrier and the ingredients are stated before the proofs; the elementary inequalities are in the Appendix. Dense in places (Lemma 4, Lemma 5), but every step is present.
- **Standalone compliance:** grep-checked. `main.tex` and `references.bib` mention no repository path, catalog vocabulary, agent or model name, attempt file or Lean module. The repository URL appears only in `\thanks` and in the one-paragraph Verification remark of Section V.
- **Build check:** `python3 scripts/check_papers.py --compile random-insertion-iid-suboptimality --strict-bib` re-run after the Pass-2 edits: `Checked 144 manuscripts: 0 error(s), 0 warning(s).` (0 undefined references or citations, 0 overfull hboxes).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **The headline is qualitative to the point of emptiness.** Theorem 2 certifies C(1/2) - I_U(1/2) ≥ 2^-10,611,047. No engineering or numerical consequence follows. Any Markov-input lower bound improves on fair input by many orders of magnitude more, though those comparisons are not rigorous statements about the *exact* fair rate. A reader could say the paper proves that one specific input law is not optimal, which "everyone believed" anyway.
2. **The deep question is untouched.** Neither the capacity nor the order of the gap is determined at any interior p. The one place where a sharp quantitative statement seems within reach, the (1-p)^4 law near p = 1, is left as a conjecture.
3. **Analyticity may be seen as expected.** It follows from exponential localization together with a Bernstein-positivity observation. A referee might call it a routine by-product.

**Why these objections are not fatal for a Note.** (1) Before this paper, the exact optimality of fair input at interior p was neither proved nor refuted for any binary synchronization channel. The only known results were near the endpoints of the deletion channel: Kanoria-Montanari for d → 0 and Drmota-Szpankowski-Viswanathan for d → 1. A clean "never optimal" statement with explicit constants is a legitimate Note-level contribution, provided it is framed candidly, which the paper does in the Abstract, Section I-C and Remark 2. (2) The localization lemma is the substantive technical step. It gives explicit exponential control at p = 1/2, where the naive union bound gives nothing. It is what makes the certified enclosure of I_U(1/2) possible, and that enclosure is, to our knowledge, the first rigorous two-sided bound on this rate. (3) The residual risk is Significance 2 versus 3.

**Pass-2 referee's own strongest case.** The sharpest objection I can make is (1) combined with novelty-by-elementarity: once one has the superadditivity bookkeeping, "mix in an exponentially rare block whose conditional mask entropy is larger" is a standard perturbation idea, and the paper needs N ≈ 10^7 only because the splitting constant K is controlled crudely. A referee could ask for at least a polynomial-size gap at one interior p before accepting. I judge this not fatal for a Note: the statement is new for every interior p, the localization of Theorem 1 (effective at p = 1/2, where a union bound gives nothing) is a genuine ingredient and not bookkeeping, and the paper states the limitation openly (Remark 2, open problem (i)). I would not accept it as a Full Paper.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No Lean formalization exists yet. Numbering follows the compiled PDF (`labels.json`).

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Lemma 1 (information identity, D_Y ≤ D(P_X‖U_n)) | proof in text; exhaustive certified cross-check `code/finite_checks.py` [I] | NONE (pending Lean) |
| Lemma 2 (chain rule, superadditivity, g_m ≤ g_{m+r} ≤ f_m, rate formula) | proof in text; cross-check [M] | NONE (pending Lean) |
| Lemma 3 (tail-swap coupling) | proof in text; cross-check [T] (TV ≤ P(no meet) exactly, gap ≤ hbar(TV)) | NONE (pending Lean) |
| Lemma 4 (no-meeting probability) | proof in text; forest/flip cross-check [F]; Pass-2 brute-force E N ≤ 2 and forest check `code/referee_lemmas.py` [L4] | NONE (pending Lean) |
| Theorem 1(a) (explicit exponential localization, K ≤ Kbar) | proof in text | NONE (pending Lean) |
| Theorem 1(b) (polynomiality, positive Bernstein coefficients, analyticity) | proof in text; Bernstein cross-check [B] | NONE (pending Lean) |
| Proposition 1 (0.3361 ≤ I_U(1/2) ≤ 0.3505) | Lemma 2(iv) (NONE) plus `code/fair_rate_enclosure.py 12` (exact counts, arb, outward rounding); independently reproduced by `code/referee_enclosure.py 12` | NUMERIC (finite part); analytic part NONE |
| Lemma 5 (constant-word inequality, δ = p²q⁴/(144 ln 2)) | proof in text; exhaustive certified cross-check [C] (N = 3, 6 at four p; N = 9 at p = 1/2); Pass-2 re-check plus direct check of the pairing bound, one-step identity and telescoping `code/referee_lemmas.py` [L5], [PAIR] | NONE (pending Lean) |
| Theorem 2 (strict suboptimality, gap ≥ ln2/(4N(2^N-1))) | proof in text | NONE (pending Lean) |
| Corollary 1 / Table II (explicit N and log₂ gap) | Theorem 2 (NONE) plus `code/constants_certified.py` (arb); independently reproduced by `code/referee_lemmas.py` [TAB] | NUMERIC (constants); analytic part NONE |
| Conjecture 1 | not a theorem; `code/vm_numerics.py` float64, NOT certified | n/a |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | What was checked |
|---|---|---|---|
| Tegin–Duman, IEEE T-IT 72(3):1437–1453, 2026 | arXiv:2411.14771v4 (18 Dec 2025), HTML. Read by a bibliographic-verification sub-agent in this drafting session and by the upstream referee (full read). | https://arxiv.org/html/2411.14771v4 | Sec. II "simple insertion channel": insertion after each bit with probability α, inserted bit uniform and independent. This is our model. Thm. 3 gives C₁(α) = 1 + α log α + G₁α + O(α^{3/2-ε}) with i.i.d. achievability, and the paper does not claim exact i.i.d. optimality. Journal volume, issue and pages are from Crossref; theorem numbering in the journal version is not checked. |
| Tegin–Duman, ISIT 2025 | arXiv:2504.14035v2 (metadata; upstream referee read it) | https://arxiv.org/abs/2504.14035 | Conference version of the same expansion. Not cited in the paper, to avoid duplication. |
| Kanoria–Montanari, IEEE T-IT 59(10):6192–6219, 2013 | arXiv:1104.5546v1 (the only arXiv version), pdftotext read by the drafter | https://arxiv.org/pdf/1104.5546v1 | Thm. 1.1 gives C(d) = 1 + d log d − A₁d + A₂d² + O(d^{3−ε}). Sec. 1 says i.i.d. Bernoulli(1/2) "achieve[s] capacity up to linear order" and incurs a loss Ω(d²). Thm. 6.1 and Rem. 6.2 cover Markov sources. The arXiv title lacks the word "binary"; the bib uses the journal title. |
| Drmota–Szpankowski–Viswanathan, ISIT 2012, pp. 2561–2565 | authors' final PDF (TU Wien), read by the drafter | https://www.dmg.tuwien.ac.at/drmota/isit2012final.pdf | Thm. 3: I(d,p) ≤ K(1−d)^{4/3} log(1/(1−d)) as d → 1 for memoryless inputs, while C(d) = Θ(1−d). The text says i.i.d. inputs "do not asymptotically achieve capacity as d → 1". |
| Rahmati–Duman, IEEE T-IT 59(9):5534–5546, 2013 | arXiv:1101.1310v4 abstract | https://arxiv.org/abs/1101.1310v4 | Uses Gallager's model, in which a bit is replaced by two random bits, and gives i.u.d. lower bounds on the mutual information. Cited only for that model and for i.i.d. achievable rates. |
| Venkataramanan–Tatikonda–Ramchandran, IEEE T-IT 59(11):6990–7013, 2013 | arXiv:1102.5112v4, pdftotext read by the drafter | https://arxiv.org/pdf/1102.5112v4 | The inserted bit duplicates x with probability α and is complementary otherwise. At α = 1/2 this is our channel. First-order Markov input achievable rates. |
| Dobrushin, Probl. Inf. Transm. 3(4):11–26, 1967 | metadata (mathnet.ru); statement as recorded in the Mitzenmacher and Cheraghchi–Ribeiro surveys | https://mathnet.ru/eng/ppi1919 | Capacity equals the limit of normalized maximal mutual information. Used only in this standard form. |
| Gallager, MIT Lincoln Lab Group Report 25G-2, Sep. 1961 | MIT scan, title page (via sub-agent) | https://web.mit.edu/gallager/www/papers/paper1.pdf | The date is Sept. 1961 per the handwritten title page, although many papers cite Oct. 1961. The report number is handwritten and was read as 25G-2. Cited for the replacement model. |
| Kalai–Mitzenmacher–Sudan, ISIT 2010, pp. 997–1001 | metadata (Crossref), plus Kanoria–Montanari's description of it | DOI 10.1109/ISIT.2010.5513746 | Cited only for the leading d log d term. |
| Mitzenmacher–Drinea 2006; Drinea–Mitzenmacher 2007; Kirsch–Drinea 2010; Fertonani–Duman–Erden 2011; Rahmati–Duman 2015; Cheraghchi J. ACM 2019; Davey–MacKay 2001; Iyengar–Siegel–Wolf 2011; Han–Marcus 2006 | metadata only (Crossref and DOIs, verified by sub-agent) | DOIs in references.bib | Cited only for their general topic (lower bounds, upper bounds, applications, HMM analyticity). No theorem numbers are cited. |
| Mitzenmacher survey 2009; Cheraghchi–Ribeiro survey 2021 | metadata; the upstream referee read Cheraghchi–Ribeiro arXiv:1910.07199v2 | DOIs in references.bib | Background surveys. |
| Mitzenmacher–Upfal, *Probability and Computing*, 2005 | not opened; Ch. 4 (Chernoff bounds) confirmed via the Cambridge chapter listing and a secondary citation | DOI 10.1017/CBO9780511813603 | Lower-tail Chernoff bound, cited as "Ch. 4" without a theorem number. |
| Pass 2: Tegin–Duman (journal metadata) | Crossref record of DOI 10.1109/TIT.2025.3644665; arXiv:2411.14771v4 HTML (abstract, Sec. II, Thm. 3) | https://arxiv.org/html/2411.14771v4 | Confirmed: IEEE T-IT 72(3):1437–1453, Mar. 2026; Sec. II "random bit insertion after each bit with probability α", inserted bits i.i.d. Ber(1/2) (the last-bit opportunity is implicit in indexing i = 1..n; immaterial for rates); Thm. 3 / Lemma 10 as cited; no suboptimality claim. |
| Pass 2: Kanoria–Montanari | arXiv:1104.5546v1, full text via pdftotext | https://arxiv.org/pdf/1104.5546v1 | Thm. 6.1: every first-order Markov source (so also i.i.d. Bernoulli(1/2)) has I ≤ 1 − d log(1/d) − A₁d + A′₂d² + κd^{3−ε} with A₂ − A′₂ ≈ 0.100 > 0; Sec. 1 sentence on Ω(d²) loss. The paper's sentence was made precise accordingly. |
| Pass 2: Drmota–Szpankowski–Viswanathan | authors' PDF (Purdue copy), pdftotext | https://www.cs.purdue.edu/homes/spa/papers/isit12.pdf | Thm. 3 (I(d,p) ≤ K(1−d)^{4/3} log(1/(1−d)) as d → 1, memoryless inputs) and the sentence "i.i.d. distributions ... do not asymptotically achieve capacity as d → 1". Matches the paper. |
| Pass 2: all 19 DOIs in references.bib | Crossref API records | api.crossref.org | Title, authors, venue, volume, issue, pages, year/month match for every entry. |

**Novelty sweep.** The upstream referee searched 2018–2026 for (a) strict i.i.d. suboptimality at every interior parameter of a synchronization channel, (b) analyticity of an i.i.d. information rate for synchronization channels, and (c) a (1−p)^4 gap law. It found nothing pre-emptive; two recent deletion-channel preprints were seen as abstracts only. The bibliographic sub-agent of this session found no "Li–Tan" paper on insertion channels; the closest is Li–Tan, "On the capacity of channels with deletions and states" (IEEE T-IT 67(5), 2021), which is not relevant and not cited.

**Pass-2 novelty sweep (independent).** Web searches (Dec. 2026) for strict suboptimality of i.i.d. input for deletion/insertion channels at every parameter, and for analyticity of i.i.d. information rates of synchronization channels, returned only the known endpoint results (Kanoria–Montanari, Drmota–Szpankowski–Viswanathan), achievable-rate papers (Venkataramanan–Tatikonda–Ramchandran, Rahmati–Duman, Fertonani–Duman) and a 2026 high-deletion lower-bound preprint (arXiv:2611.36585, abstract only). A recent deletion-channel survey statement that optimality of i.i.d.-run inputs is known only as d → 0 is consistent with the paper's positioning. **Han–Marcus applicability:** under fair input the output is i.i.d. fair and independent of the genuine/inserted labels, so I_U = 1 − h(p) + a, with a the conditional entropy rate of the alignment given both strings. This is a pair-HMM alignment entropy with unbounded drift, not the entropy rate of one finite-state hidden Markov process, so the Han–Marcus theorem does not apply directly. The paper's statement of this point is accurate.

**Deliberately not cited.** An earlier unaudited internal note claimed that Tegin–Duman's linear coefficient is off by a factor. That claim has not been independently audited, so the paper neither states nor cites it.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafter, AI agent)

- **Source material.** The drafter used three unrefereed research notes and one independent referee audit of them. The audit gave Claims 1–2 a PASS and Claim 3 a conditional PASS, and recommended drafting the work as a Note. The drafter followed that recommendation:
  - Theorem 1 is the audit's Claim 1, with the constants restated in closed form.
  - Theorem 2 is Claim 2, with the referee's sharpened constant p²q⁴/(144 ln 2). The full proof of the three-site pairing is in Lemma 5.
  - Claim 3, the (ln 2)Vq⁴ law, is **demoted to Conjecture 1**. Its three imported lemmas are endpoint localization, V_m → V with V > 0, and the uniform log-moment expansion. The log-moment expansion exists only as a sketch, and V > 0 was checked only numerically. Writing complete proofs of all three would have doubled the paper and still left the Lean gate. The paper calls V a limit and not a closed form, and its value is labelled a numerical estimate.
- **Mathematical correctness.** The drafter re-derived every step and found the following.
  - Lemma 3: consistency of the swapped pair uses L_τ ≤ 2τ ≤ m, and the involution preserves the meeting time.
  - Lemma 4: (X, H') is distributed as fair ⊗ prior. The counts are binomial. Outward flips preserve no-meeting, the emitted word and consistency. The comparison graph is a forest because all edges point the same way and in- and out-degrees are at most 1, so the expected count is at most 2.
  - Lemma 5: in the hybrid step, the inserted bit is fair given W. The three-site pair agrees off j after zeroing, at (0,0,·,c). Pairs at a fixed j are disjoint. Cauchy–Schwarz runs over 2N steps.
  - Theorem 2: only constant blocks are cut, the χ² identity holds, and θ is optimized.
  - Theorem 1(b): polynomiality holds because the posterior is uniform at fixed count, and the radius condition is ln(1 + r/μ₀) ≤ p₀q₀/128.
  - Two statements were added: the explicit rate a − a_m ≤ hbar(5e^{−mpq/64}) and the bound |I_U^{(n)}/n − I_U| ≤ max{log(n+1), K}/n. Both are proved in the text.
  - The Discussion's claim that β_{m,1} does not depend on the input is proved there by a parity bijection. It is also checked numerically for m ≤ 13.
- **New in this pass (needs Pass-2 audit).**
  - Proposition 1 (certified enclosure at p = 1/2, m = 12) was computed by the drafter's own code. A naive and a vectorized implementation agree for m ≤ 5 at p = 1/2 and p = 1/5.
  - The table of constants was recomputed independently in arb. It reproduces the referee's K ≤ 830.04 and N = 10,611,021 at p = 1/2. At p ≠ 1/2 it is smaller than the referee's values because of the min with h(p), using a ≤ b₁ = h(p).
- **Standalone and formatting.** The document class, abstract (246 words, no math displays, no cites) and IEEEkeywords follow the template. `\thanks` carries the contact, the companion URL and the repository URL. The acknowledgment states that Lean is pending and includes the verbatim Alphabet disclaimer. Every one of the 20 bib entries is cited and has a DOI where one exists.
- **Issues identified and resolved during drafting.**
  - The undefined `\qedhere` (no amsthm) was removed.
  - A notation clash between the output prefix π and the posterior probabilities was fixed by renaming the latter to κ.
  - Three overfull boxes were fixed.
  - The abstract was trimmed to fit the limit.
  - The Kanoria–Montanari, Kalai–Mitzenmacher–Sudan and Drmota–Szpankowski–Viswanathan statements were rewritten to match the text actually read.

### Round 2 (2026-12-14, Pass 2: fresh-context adversarial referee, AI agent; did not write the paper)

**Independent re-derivation (every numbered result).**
- **Lemma 1.** H(A,Z) = nh(p) + np; H(Y|X=x) = nh(p) + np − H_n(x); H(Y) = H(S) + E S − D_Y; D(P_Y‖Q_Y) = D_Y because the length law is input-free; data processing. PASS.
- **Lemma 2.** (i) The chain rule; given A_{1:i−1}, the suffix output is the output of x_{i:n} under an independent history. (ii)/(iii) revealing a split length; the first m output bits depend only on the first m sites. (iv) The two error terms H(S)/n ∈ [0, log(n+1)/n] and −Σ(a − a_m)/n ∈ [−K/n, 0] have opposite signs. PASS.
- **Lemma 3.** L_τ ≤ 2τ ≤ 2k ≤ m keeps both swapped histories consistent with π; the product prior weight is preserved; the meeting time is unchanged, so the swap is an involution of M; T(H̃) = T(H′) because S̃ = L_τ + S′ − L′_τ = S′; TV ≤ P(Mᶜ); |h(x) − h(y)| ≤ h̄(|x − y|) plus Jensen. PASS.
- **Lemma 4 (priority).** Step 1: (X, π, H′) has the law of (X, π, H), so H′ is a prior draw independent of X. Step 3: (1,2) and (2,1) with inserted bit X_{2i} both emit X_{2i−1}X_{2i}X_{2i}; the pair events are independent with probability qp/2 = ρ. Step 4: each outward flip changes only L′_{2i−1}, by +1 (ahead) or −1 (behind), so non-meeting and consistency are kept and the 2^{C} masks restricted to sites 1..k are distinct. Step 5: given the mask, π is uniform; the k − 1 test equalities join distinct positions; every vertex has in- and out-degree ≤ 1 and all edges point the same way, so an undirected cycle would be a directed one, which is impossible (the 2-cycle case included). The system therefore has probability exactly 2^{−(k−1)}, and E N ≤ 2. Markov's inequality finishes the proof. Brute-force E N ≤ 2 (k ≤ 5, three values of p) and the forest property (k ≤ 7) re-checked by my code. PASS.
- **Theorem 1(a).** d ≥ (m − 3)/4 and pq ≤ 1/4 give dρ/8 ≥ mpq/64 − 3/256; 2^{1−dρ/2} ≤ 2e^{−dρ/8} because (ln 2)/2 > 1/8; the cases m ≤ 3 (d = 0, u_m = 4) are trivial; b_1 = h(p) and a_1 = 0. PASS.
- **Theorem 1(b) (priority).** Given K = k the posterior is uniform and the law of (A, Y) given K is p-free, so a_m is a polynomial. a_{m+1} − a_m = Σ_k c_{m,k} q^k p^{m+1−k} with c_{m,k} = C(m+1,k) E_U I(A_1; A_{m+1} | Y, X, K = k) ≥ 0. On |z − p_0| ≤ r with ln(1 + r/μ_0) ≤ p_0q_0/128, the k-th term has modulus at most (1 + r/μ_0)^{m+1} c_{m,k} q_0^k p_0^{m+1−k}. With a_{m+1} − a_m ≤ a − a_m ≤ h̄(5e^{−mp_0q_0/64}) this is O(m e^{−mp_0q_0/128}), which is summable, so the convergence is uniform on the closed disk (Weierstrass M-test) and the limit is holomorphic inside. **Domain:** the union over p_0 of these disks, of radius ≈ min(p_0,q_0)·p_0q_0/128, which shrinks at the endpoints. Real points of each disk lie in (0,1) because r < μ_0. **Fix:** the statement said "a_m → a uniformly on a complex neighborhood", where a is defined only on reals. It now states uniform convergence on a closed disk around each point, with a holomorphic limit agreeing with a on the real points, and the proof records r < μ_0. PASS after wording repair.
- **Proposition 1 (priority).** The bracket a_m ≤ a ≤ b_m is Lemma 2(iv) with **no localization error**: a = lim a_m with a_m nondecreasing, and a ≤ b_m for every m by averaging g_{m+r}(xz) ≤ f_m(x). Both endpoints are therefore valid bounds on the limit, not just on the m = 12 quantities. At p = 1/2, h(p) = 1, so I_U = a. My own implementation (`code/referee_enclosure.py`) enumerates all 3^m histories per word explicitly (not the drafter's method), aggregates exact integer statistics, and evaluates in arb. It reproduces every a_m, b_m for m ≤ 12 to all six printed digits: a_12 ≥ 0.336178, b_12 ≤ 0.350413. It also checks Σ_{m′≤m} a_{m′} = E_U H_m exactly (Lemma 2(i)), with H_m computed by a different formula (Σ_y P(y) log n(y)). Outward rounding verified. **Sharpening:** the same code at m = 13 (3.7 min on 10 cores) gives a_13 ≥ 0.336395 and b_13 ≤ 0.347987, i.e. 0.3363 ≤ I_U(1/2) ≤ 0.3480. This is now mentioned in the proof of Proposition 1. The statement keeps the m = 12 bracket, which two independent implementations reproduce. PASS.
- **Lemma 5 (priority).** The telescoping (3) holds because Y^{(j)} is a function of (A, Z) from which Z is recoverable given A. In the one-step bound, on the event that position j holds Z_i, W is a function of (A, Z_{−i}), so Z_i is fair given W. Strong concavity gives h(β + γ/2) − h(γ/2) ≥ 2αβ/ln 2, since t_1 is the (α, β)-mixture of t_0 and t_2 and h(t_0) = h(t_2). The pairing: (2,1,1) emits a U b c and (1,1,2) emits a b c U′; zeroing positions < j = s_0 + 3 gives (0, U, b, c) and (0, 0, c, U′), which agree off j when U = 0 and U′ = c; both have mass P(η)pq²/2; disjointness at fixed j holds because group output blocks are disjoint within a history. Cauchy–Schwarz over 2N steps; E G² ≥ (N/6)². **Independent exhaustive checks** (`code/referee_lemmas.py`): the inequality itself (N = 3, 6 at p ∈ {1/5, 1/2, 3/4, 9/10}; N = 9 at p = 1/2), and, newly, a *direct* check of the internal pairing claim Σ_j E min{α_j, β_j} ≥ G(x)pq²/2, of the one-step identity, of the strong-concavity inequality in every cell and of (3) (N = 3, 6; p = 1/2, 1/5). The pairing bound is attained with equality at N = 3. Minimum actual/bound ratios match the drafter's (24.53, …, 129.63). PASS.
- **Theorem 2.** Only constant blocks are cut, so the penalty is (b + 1)K + bK; E|J| = Bθ; χ²(P‖U_N) = θ²(2^N − 1); θ = ln 2/(2(2^N − 1)) gives θ/2 per block; the compact-interval uniformity follows because u_m depends on p only through pq. PASS.
- **Corollary 1 / Table II.** Recomputed in arb with my own summation (D chosen independently; tail from Appendix item 8, re-derived): K̄ = 1438.8245 (p = 1/10, 9/10), 987.0272 (1/4, 3/4), 830.0375 (1/2), each below the printed value. δ lower bounds match. Each printed N is a multiple of 3, satisfies Nδ ≥ 2K̄ + 1, and is the least such multiple. log₂(ln 2/(4N)) − N = −10,611,046.87 at p = 1/2 (and analogously in the other rows), so each printed integer exponent is a valid, correctly rounded-down bound. PASS.
- **Discussion claims.** The parity bijection behind the input-independence of β_{m,1} is correct: with one missing insertion, output position t can be genuine only for index ⌈t/2⌉ (t odd) or t/2 + 1 (t even). The q²-coefficient formula is correct. Conjecture 1 is correctly labelled, and its numerics are labelled uncertified. The four-site comparison constant p⁴q⁴/(256 ln 2) in Remark 2 is consistent with mass p²q²/2 per qualifying group, which occurs with probability 1/2.

**Model and literature.** The model matches Tegin–Duman's "simple insertion channel" (arXiv v4, Sec. II) and VTR at α = 1/2. All 19 DOIs were checked against Crossref. **Fix:** the Kanoria–Montanari sentence said that they showed i.i.d. Bernoulli(1/2) "loses Ω(d²)". What their Thm. 6.1 actually shows is a d²-order shortfall for every first-order Markov input, i.i.d. Bernoulli(1/2) included. The sentence now says exactly this.

**Other edits.** The Verification paragraph (Sec. V) now records that Proposition 1, Table II and the Lemma 5 checks were reproduced by a second, independent implementation. `code/README.md` documents the two referee scripts and their outputs.

**Standalone check.** grep for repository, catalog, agent, attempt and Lean-module vocabulary in `main.tex` and `references.bib` finds nothing beyond the permitted URLs in `\thanks` and the one-paragraph Verification remark. No amsthm, no `\tableofcontents`. The abstract is a single paragraph without math displays or citations.

**Remaining issues.** None mathematical. Lean formalization is pending, which caps Correctness at 4 and blocks `t-it-ready`.

## Known Limitations / Fatal Weaknesses (if any)

- The gap in Theorem 2 is non-quantitative in practice.
- Nothing is formalized in Lean.
- The Proposition 1 bracket has width 0.0142 (0.0117 with m = 13, single implementation). Further tightening costs about 6^m in total.
- Conjecture 1 rests on unrefereed sketches and float64 numerics.

## Concrete Next Steps

1. (Done 2026-12-14.) Fresh-context Pass-2 adversarial referee; see Round 2.
2. Lean 4 formalization of the combinatorial cores. Good first targets are the forest lemma and flip invariance (Lemma 4, Steps 2–5), the χ² identity, and the strong-concavity step.
3. Coordinator: register the slug in `build.py` and run `stamp_paper_dates.py --check`.
