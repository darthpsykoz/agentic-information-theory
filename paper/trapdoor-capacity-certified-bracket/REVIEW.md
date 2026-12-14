---
paper: trapdoor-capacity-certified-bracket
editorial_status: archive-or-delete
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass 2 (fresh-context adversarial referee): the mathematics is correct (Lemmas 1-3 and Remark 1(iv) re-derived, both certificates re-run and their code audited) and the bracket 0.5748757951 <= C_trapdoor <= 0.5749650010 stands; but the concurrent Zenodo release (22 Nov 2026) already contains both methodological ingredients (an equivalent finite-state reduction of the dual program and the joint-state Birch bound) together with a better floor, so relative to all public work the note contributes only an independent, exactly checked ceiling 3.3e-6 lower. Referee scores C4 N2 S2 E4; referee recommends archive-or-delete (or folding into a broader certified-FSC note); held at major-update pending coordinator decision and the Lean gate."
next_steps: "Archived by coordinator decision (2026-12-13) on the Pass-2 recommendation: Novelty 2 and Significance 2 under Sec. 2 after the concurrent-release overlap. No further drafting. Reopen only if a new ingredient appears, e.g. a floor above 0.5749320 with a certificate, a proof that the window bound converges to C, or a structural theorem on the optimal input; or fold the method into a broader note on certified bounds for unifilar finite-state channels."
tags: [trapdoor-channel, chemical-channel, finite-state-channels, channel-capacity, dual-capacity-bound, markov-test-distributions, birch-bounds, certified-computation]
---

# Peer Review & Editorial Ledger: `trapdoor-capacity-certified-bracket`

## Coordinator Decision (2026-12-13)

**Archived (`archive-or-delete`).** The coordinator accepts the Pass-2 recommendation. The mathematics and both certificates are correct. But the concurrent public release of 22 Nov 2026 already contains both methods (the window-state dual reduction and the state-conditioned Birch bound) and a higher floor (0.5749320). Only a 3.3e-6 improvement of the ceiling remains, which is incremental under Sec. 1.5(2) (Novelty 2, Significance 2). The manuscript is kept as a record, with all Pass-2 corrections applied.

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 1 only.
- **Preprint category:** `Note Preprint`. The contribution is a certified two-sided numerical bracket for one classical channel. The bracket is about 145 times narrower than the published one. The tools are the dual capacity bound with Markov test distributions (Topsøe; Huleihel et al. 2021) and a Birch-type bound. The new technical points are modest. The belief identity is elementary and possibly folklore. The finite-state "ball relaxation" turns the bound into a convex program with an exactly checkable potential certificate. There is no structural theorem about the capacity, which is why this is a Note and not a Full Paper. This agrees with the earlier fresh-context referee assessment of the underlying result (Correctness 5, Novelty 3, Significance 3, Exposition 3–4, Note).
- **4-axis self-scores by the drafting agent (NOT a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Both certificates were re-run by the drafter, and earlier by an independent referee, with matching outputs. The three analytic lemmas are complete in the text but are **not Lean-formalized** (verdict `NONE`), so this axis cannot reach `5/5` under §1.6 until they are formalized or ruled admissible.
  - **Originality & Technical Novelty:** `3/5`. The novelty lies in the finite-state relaxation and the certification, not in the duality method.
  - **Significance & Scope:** `3/5`. The channel is classical and has been open since 1961, and the published gap shrinks from 1.3e-2 to 8.9e-5. However, a concurrent unrefereed release already claims a higher floor and a nearby ceiling, and there is no exact value or structural result.
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I has a roadmap and a comparison table, and the certificate mechanics are in the appendices. The PDF has 16 pages, including a one-page kernel table.
- **Standalone compliance:** grep of `main.tex`/`references.bib` for repository terms (catalog, attempt, InfoTheory, REVIEW, CI, repository script, agent/model names) finds none. The manuscript mentions only "supplementary verification code" and the two required URLs in `\thanks`.
- **Build check:** `tectonic -X compile main.tex` gives 0 errors, 0 undefined references/citations, 0 overfull hboxes, and 0 hyperref bookmark warnings. For the `check_papers.py` result, see the Round 1 log.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Incrementality and method overlap.** The upper bound is the dual capacity bound with an order-15 Markov test distribution. Huleihel et al. (2021) introduced exactly this framework for the trapdoor channel, and the higher-order evaluation is "more of the same". The lower bound is a Birch bound for an optimized Markov input, which is textbook. A strict AE could call the paper a computation, not a contribution.
- **Pre-emption by unrefereed work.** A public, unrefereed release (Zenodo, 22 Nov 2026, three weeks before this draft) claims 0.5749319 <= C <= 0.5749683. Its floor beats ours by 5.6e-5, and its ceiling is only 3.3e-6 weaker than ours. If that release is correct, our only strict improvement is 3.3e-6 on the ceiling, and our floor is dominated.
- **No structural insight.** The paper proves neither convergence of the window bounds nor anything about optimal inputs. The bracket is not tight, and both sides are still moving.
- **Why the objection is (probably) not fatal for a Note.**
  - (a) Against the refereed literature, the bracket is new and large: the published gap [0.572, 0.58496] narrows by about 145x. The paper also corrects the impression from Huleihel et al. 2024 that ~0.5765 is the best available upper estimate.
  - (b) Both certificates are reproducible with small, dependency-free scripts. The upper-bound certificate is checked twice, by independently written verifiers, in exact integer arithmetic. The unrefereed release is cited honestly and not relied on.
  - (c) The finite-state relaxation (Lemma 2 plus Remark 1) is a reusable idea for unifilar channels whose state belief is input-determined. It removes the continuous belief state from the Huleihel et al. dynamic program and makes the bound a convex program with a one-table certificate.
  - A referee could reasonably score Novelty or Significance at `2`. In that case the honest outcome is `archive-or-delete`, or merging the result into a broader note on certified finite-state-channel bounds (for example together with the Ising-channel note).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (belief identity; $H(Y^n\mid x^n)=\sum_t\lvert x_t-\beta_{t-1}\rvert$) | none; complete proof in text (~8 lines) | `NONE` (Lean queue) |
| Lemma 2 (window dual bound, any $\ell$ satisfying Kraft and any potential $h$; every $s_0$, every input law) | none; complete proof in text | `NONE` (Lean queue) |
| Theorem 1 ($\rho(\ell_{16},h_{16})=574965001/10^9$, hence $C\le0.574965001$) | `code/referee_verify_upper.py cert_k16.npz` (integer-only Kraft enclosure, exact big-integer recursion, exact rational max); second verifier `code/certify_dual.py` | `NUMERIC` |
| Lemma 3 (Birch-type lower bound conditioned on the joint state) | none; complete proof in text; uses Birch 1962 / Cover–Thomas §4.5 argument (cited) | `NONE` (Lean queue) |
| Theorem 2 ($H(Y_{20}\mid Y^{19},Z_0)\ge0.93687148524$, $\mu$ exact, hence $C\ge0.5748757951$) | `code/referee_certify_lower.py inputs.json 7 20` (exact rationals for $\pi,\mu$; directed binary64 rounding; libm-free log enclosures) | `NUMERIC` |
| Table II (other certified window rows: $k=2$ HSPKS law; RVI potential; $D=10^{12}$) | `code/referee_verify_upper.py` with `--own-h` / `--D 1000000000000 --slack 2`; $k=2$ via the command in `code/README.md` | `NUMERIC` |
| Table III (orders 3–7 lower bounds) | `code/referee_certify_lower.py inputs.json m N` | `NUMERIC` |
| Prior-art values in Table I (log φ, ½log2(5/2), log2(3/2), 0.5765, 0.5, 0.572, 0.57246, unrefereed bracket) | cited | `CITED` |
| Remark 1 (convexity; constant-word floor; relation to HSPKS; monotonicity) | Remark only. Item (ii) is a one-line consequence of the proof of Lemma 2. Item (iii) is numerically checked ($k=2$ row of Table II). Item (iv) is explicitly "not formalized, not relied on" (calculation re-derived by the Pass-2 referee). | — |
| Remark 2 (decay in $k$; values for $k=13,14,15$) | Remark only. The values come from the original search-and-certify runs; those certificates were not archived and were **not** re-run. The text says they are reported for orientation only. | — |

### Reproduction commands and runtimes (run by the drafting agent on 2026-12-13; Apple M4, 10 cores, Python 3.14.3, NumPy 2.4.4)

Run from `paper/trapdoor-capacity-certified-bracket/code/`:

| Command | Output (key line) | Wall time |
|---|---|---|
| `python3 -I referee_verify_upper.py cert_k16.npz` | `max Kraft sum (rigorous upper bound) = 1 - 5.5476e-09`; `certified: C_TD <= 574965001/1000000000 <= 5749650010e-10`; argmax `(b,x)=(0,0)` | 0.63 s |
| `python3 -I referee_verify_upper.py cert_k16.npz --own-h` | `RVI: iterations 156, span 9.881e-14`; `C_TD <= 15072362522217/26214400000000 <= 5749650011e-10` | 0.85 s |
| `python3 -I referee_verify_upper.py cert_k16.npz --D 1000000000000 --slack 2` | `max Kraft sum = 1 - 1.3897e-12`; `C_TD <= 71870624081/125000000000 <= 5749649927e-10` | 0.73 s |
| `python3 -E -s certify_dual.py cert_k16.npz` | `k=16: C_TD <= 574965001/1000000000 <= 5749650010e-10 (max Kraft sum 0.999999994452432)` | 0.72 s |
| `python3 -I referee_test_upper_bruteforce.py` | `brute force ok` | < 1 s |
| k=2, q(0\|0)=q(1\|1)=2/3, `referee_verify_upper.py k2.npz --own-h` | `RVI: iterations 22`; `C_TD <= 584962509/1000000000 <= 5849625090e-10` (log2(3/2)=0.58496250072) | < 1 s |
| `python3 -I referee_certify_lower.py inputs.json 7 20` | `exact pi in 0.8s; mismatch = 0.361995690076; #z with pi>0: 148`; `H(Y_n\|Y^(n-1),Z_0) >= 0.936871485243; C_TD >= 5748757951e-10` | **351 s** (real 351.2 s; well under 1 GB) |
| `python3 -I referee_certify_lower.py inputs.json 7 16` | `>= 0.936850174677; C_TD >= 5748544846e-10` | 24.3 s |
| `python3 -I referee_certify_lower.py inputs.json 7 12` | `>= 0.936627678328; C_TD >= 5746319882e-10` | 3.0 s |
| `python3 -I referee_certify_lower.py inputs.json 6 16` | `mismatch = 0.362085745352; >= 0.936861531735; C_TD >= 5747757863e-10` | 6.5 s |
| `python3 -I referee_certify_lower.py inputs.json 5 16` | `>= 0.937265007401; C_TD >= 5747332939e-10` | 2.4 s |
| `python3 -I referee_certify_lower.py inputs.json 4 16` | `>= 0.937890597150; C_TD >= 5743668686e-10` | 0.8 s |
| `python3 -I referee_certify_lower.py inputs.json 3 18` | `mismatch = 0.365848717646; >= 0.938552879228; C_TD >= 5727041615e-10` | 1.2 s |
| `python3 -E -s referee_test_lower_bruteforce.py` | certified ≤ exact in all 4 states; gaps 8.2e-13 to 1.26e-12 | < 5 s |
| `python3 -E -s load_inputs.py && python3 -E -s certify_lb.py P3.npy 18` (non-rigorous cross-check) | `certified C_TD >= 0.5727041606` (float64 + 1e-9 budget) | 1.1 s |

All runs reproduce the referee's recorded values exactly (upper: 0.5749650010 / 0.5749650011 / 0.5749649927; lower: 0.5748757951 at N=20, 0.5748544846 at N=16, 0.5727041615 for order 3). The drafter's runtime for order 7, N=20, is 351 s, against the referee's 286 s; the difference is machine load.

**Outward-rounding audit of printed constants.**
- *Upper bounds, rounded up.* The exact value is $574965001/10^9$, so `0.5749650010` and `0.574965001` are exact. The other rows are rounded up: `0.5749650011`, `0.5749649927`, `0.5849625090`. The combined value `0.5749650` in Sec. V equals the exact value.
- *Lower bounds, rounded down.* The C bounds are the script's `lb.numerator*10**10//lb.denominator`.
- *Fix made during drafting.* The script prints $H$ with `float(H):.12f`, which rounds to nearest and so is **not** a valid printed lower bound in the 12th digit. The manuscript therefore prints $H$ truncated to 11 digits, e.g. `0.93687148524`. Such a value is valid, because the 12-digit print pins $H_{\rm lo}$ to within $5\times10^{-13}$.
- *Mismatch rate μ.* This is an exact rational, printed truncated to 12 digits from the exact Fraction (`0.365848717645`, `0.362085745351`). It is not the script's rounded print (`…646`, `…352`). Recomputed by `exact_stationary` in `referee_certify_lower.py`.
- *Gap figures.* Width $0.5749650010-0.5748757951 = 8.92059\times10^{-5}$, printed "8.92e-5" and "below 0.00009". Published gap $0.5849625007-0.572=1.29625\times10^{-2}$; ratio 145.3, printed "about 145". Distance to the unrefereed bounds: floor $0.57493196741521-0.5748757951=5.62\times10^{-5}$; ceiling $0.574968285761-0.574965001=3.28\times10^{-6}$.

**Trusted base.**
- *Upper bound.* CPython integers and `fractions.Fraction`, NumPy object arrays of Python ints, and NumPy float64 used only to *propose* integers. The second verifier also uses `decimal` (correctly rounded `exp`/`ln`).
- *Lower bound.* Exact Fractions for $\pi$ and $\mu$, and IEEE-754 binary64 round-to-nearest for `+`, `*`, `/` together with exact `frexp`, `floor` and `nextafter`. No `log2`/`exp` accuracy is assumed: enclosures come from integer artanh series with tail bounds. `math.fsum` is correctly rounded.
- *Lines audited by the drafter.* Kraft enclosure direction ($U\ge2^{-L/D}$ via $\ln2$ lower bound and $e^{y}$ lower Taylor sum); expected-length recursion ($s\ne x_t$ branch mixes `F0[w1]+F1[w0]` with weight 1 each, $s=x_t$ branch doubles), cross-checked by the $k=4$ brute force; bracket orientation ($2G-2\cdot\mathrm{scale}\cdot\mathbf 1[b\ne x_1]+E2H(\sigma')-2H(\sigma)$); monotonicity of $\varphi$ and the clipping of $\log\frac{A}{B}$ at 0; downward `nextafter` after each RN op; underflow impossible (smallest path mass ≳ $2^{-21\cdot20}$).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Huleihel, Sabag, Permuter, Kashyap, Shamai (2021) | **Published** IEEE T-IT 67(9):5674–5692, Sep. 2021 (author-hosted PDF with IEEE Xplore stamp). The referee read arXiv:1911.02113v3 (11 Jul 2021); I checked its abstract page. | `https://www.ee.bgu.ac.il/~haimp/IT_Computable_Upper_Bounds_on_the_Capacity_of_Finite-State_Channels.pdf`; `https://arxiv.org/abs/1911.02113v3` | Abstract (0.661 → 0.584; lower 0.572); Sec. I text "0.572 ≤ C ≤ 0.661" from [13] and [14]; Sec. V-A trapdoor definition; eq. (18) "0.572 ≤ C_trapdoor ≤ 0.6610"; **Theorem 7** $C\le\log_2\frac32$; App. D (first-order Markov Q-graph, $R(0\mid0)=R(1\mid1)=2/3$); Thm 3 (unifilar dual bound, DP state $z_{t-1}(q,s)$); refs [9] Blackwell (pp. 182–193), [10] Ahlswede–Kaspi, [12] PCVW, [13] Kobayashi–Morita–Hoshi AEW 2003 pp. 9–10, [14] Lutz ISIT 2014 pp. 2914–2918, [15] Topsøe, [16] Csiszár–Körner |
| Huleihel, Sabag, Permuter, Kostina (2024) | **Published** IEEE T-IT 70(1):16–29, Jan. 2024 (author-hosted PDF) and arXiv:2303.18008v2 (22 Jun 2024) | `https://www.ee.bgu.ac.il/~haimp/IT_Capacity_of_Finite-State_Channels_With_Delayed_Feedback.pdf`; `https://arxiv.org/pdf/2303.18008v2` | **Theorem 8** ($C^{fb}_2=\log_2\frac32$); eq. (16) chain; **eq. (17)** $C_3^{fb}\le0.5782$, $C_4^{fb}\le0.5765$, called "simulations" that "suggest C ≤ 0.5765". Identical in both versions. Note: the 0.572 lower bound is attributed to [27] (Kobayashi–Morita–Hoshi AEW 2003) in the introduction but to [37] (Kobayashi–Morita, ISIT 2002) in the bullet after Theorem 8. We follow the 2021 paper's attribution. |
| Permuter, Cuff, Van Roy, Weissman (2008) | arXiv cs/0610047v1 (9 Oct 2006). Journal metadata IEEE T-IT 54(7):3150–3165, Jul. 2008, via Crossref (DOI 10.1109/TIT.2008.924681). | `https://arxiv.org/pdf/cs/0610047v1` | Abstract (feedback capacity = log of golden ratio); eq. (48) ≈ 0.6942; "chemical channel" name (Fig. 1, footnote 1, attributed to T. Cover); ref [1] Blackwell, pp. 183–193 (vs. 182–193 in HSPKS; bib follows the published HSPKS form) |
| Lutz (2014) | arXiv:1401.4575v1 (18 Jan 2014), titled "Various views on the trapdoor channel and an upper bound on its capacity". The ISIT 2014 title and pages come from HSPKS ref. [14]; DOI 10.1109/ISIT.2014.6875367 from the IEEE index. | `https://arxiv.org/pdf/1401.4575v1` | Abstract: $\frac12\log_2\frac52\approx0.6610$ is an upper bound, which "proves that feedback increases capacity" |
| Tsur, Aharoni, Goldfeld, Permuter (2024) | arXiv:2301.00621v1 (2 Jan 2023). Journal IEEE T-IT 70(3):1652–1670, Mar. 2024, via Crossref (DOI 10.1109/TIT.2023.3335863); not read. | `https://arxiv.org/pdf/2301.00621v1` | Sec. 5.0.3: "estimate for the feedforward capacity of the trapdoor channel … $\hat C\approx0.57246$". **Non-blocking:** confirm the value is unchanged in the journal version. |
| Moki & Julio (2026), unrefereed | GitHub README (`Hashirama1337s/certified-trapdoor-channel`, release v1.0, published 2026-11-22) and Zenodo API record 24443962 (concept DOI 10.5281/zenodo.24443961, creators "Moki & Julio", publication date 2026-11-22, version 1.0), read 2026-12-13 | `https://github.com/Hashirama1337s/certified-trapdoor-channel`; `https://zenodo.org/api/records/24443962` | Claimed $0.57493196741521\le C\le0.574968285761$; 1920-state run-length input at depth 24; order-15 output-model dual; "Written with AI assistance"; "Nothing here is peer reviewed"; assumption A1 (IEEE rounding). Certificates **not** checked. |
| Kobayashi, Morita, Hoshi (2003) | **Not accessed.** No open copy found. Cited only "as quoted in" HSPKS 2021 (eq. (18), ref. [13]); bibliographic data from HSPKS [13] and HSPK [27]. | — | value 0.572 only |
| Ahlswede, Kaspi (1987) | **Not accessed.** The Bielefeld repository copy is blocked by a bot wall; Semantic Scholar lists it as green OA, but the fetch was denied. Metadata via Crossref (IEEE T-IT 33(3):310–314, May 1987). The zero-error capacity 1/2 is cited as "recalled in" HSPKS 2021 Sec. V-A. | — | zero-error capacity 0.5 (via HSPKS) |
| Blackwell (1961) | **Not accessed.** Bibliographic data from HSPKS [9] (pp. 182–193; PCVW gives 183–193). | — | channel introduction only |
| Topsøe (1967); Csiszár–Körner (1981) | Not re-read; cited for the attribution of the dual bound, exactly as in HSPKS Sec. I ("attributed to Topsøe [15] — see [16, p. 147, Problem 1]") | — | generic |
| Birch (1962); Cover–Thomas (2006) §4.5 | Not re-read (standard). The proof of Lemma 3 is self-contained; these are cited for the method. | — | generic |
| Arnold et al. (2006) | Not re-read; metadata via Crossref (IEEE T-IT 52(8):3498–3508). Cited generically for simulation-based rate estimation. | — | generic |
| Chen–Sakai, arXiv:2611.24700v1 (18 Nov 2026), grabbag channel | Checked during the novelty search, **not cited**. Its Table I restates the trapdoor bounds as 0.572·ln2 ≤ C ≤ ln(3/2) nats (analytical) and 0.5765·ln2 (numerical, from HSPK eqs. (16)–(17)). It gives no new trapdoor bound. | `https://arxiv.org/pdf/2611.24700v1` | Table I |

**Novelty search (2026-12-13).**
- Web search "trapdoor channel capacity without feedback new bounds 2026".
- Crossref lookups for all cited journal papers.
- The referee's earlier searches (same day), recorded in the underlying referee report: "trapdoor channel capacity without feedback bounds"; "… lower bound Markov input 2024/2025/2026 arXiv"; "… feedforward capacity estimate neural / reinforcement learning / simulation-based".

No refereed or arXiv bound inside $[0.572, 0.5765]$ was found other than the unrefereed release above.

## Round-by-Round Review Log

### Round 0 (2026-12-12/13, prior independent agents, recorded for provenance)
- A first agent derived the window dual bound and certificates. A fresh-context referee re-derived Lemmas 1–3 (the belief identity, the window bound, and the Birch-type bound) and re-verified the k=16 certificate with independent code. The referee also upgraded the lower bound from a float64 a-priori budget to outward-rounded arithmetic (0.5748757951) and corrected two text errors in the original write-up. First, the relation to the unrefereed release: that release's floor is **higher** than ours and its ceiling is **looser**. Second, the 0.572 citation is AEW 2003, not ISIT 2003. Referee assessment: Correctness 5, Novelty 3, Significance 3, Exposition 3–4, Note.

### Round 1 (2026-12-13, drafting agent, Pass 1)
- **Mathematical correctness.**
  - *Lemma 1.* Re-derived. Coin independence covers the case of equal balls.
  - *Lemma 2.* Re-derived. Its scope is now explicit: every $s_0$, every input law, $n\ge k$. The proof also needs $\rho\ge0$ to replace $(n-k+1)\rho$ by $n\rho$. This is now proved in the text via the constant word, and it is the source of Remark 1(ii).
  - *Lemma 3.* Rewritten so that it needs neither the existence of the limit nor independence of $s_0$. The argument is: $C_n(0)=C_n(1)$ by complement symmetry; then $I\le1+nC_n(s_0)$ via conditioning on $S_0$; then $H(Y^n\mid X^n)\le1+n\mu$; then $\frac1nH(Y^n)\ge\bar H$; and finally the Birch step through $Z_0$ and the Markov property. The realization of the stationary chain with input randomness and coins is stated explicitly, so that the conditional input law given $S_0=s$ is a legitimate channel input.
- **Rounding fixes.** See the audit above. The $H$ values were truncated to 11 digits, and μ was re-derived exactly and truncated.
- **Literature fixes applied from the referee report.**
  - 0.572 is attributed to Kobayashi–Morita–Hoshi, AEW 2003, pp. 9–10, quoted via HSPKS eq. (18).
  - The unrefereed release is described correctly: its floor is higher, and its ceiling is 3.3e-6 looser.
  - Tsur et al. 0.57246 is cited as an *estimate*.
  - HSPK eq. (17) is cited as uncertified "simulations".
  - The delayed-feedback paper is by Huleihel, Sabag, Permuter, **Kostina** (not Kashyap).
- **Scope honesty.**
  - The k = 13–15 window values could not be re-run (no stored certificates). They appear only in Remark 2, labelled "for orientation only; we do not rely on them".
  - Monotonicity ($\rho_k^*\le\rho_{k-1}^*$) is a remark, not a lemma, because its β-mixture calculation is only sketched.
  - The claim that the bound "would remain valid if the encoder learned the ball" was removed as unproved. It was replaced by an exact description of the only loss: the maximum over $b$ in place of the average under $\beta_{u-1}$.
- **Standalone formatting.**
  - Document setup: IEEEtran 12pt one-column, `newtxtext`, no `amsthm`, `\IEEEPARstart`, `\markboth` with the short title only, `\thispagestyle{plain}`, `% PAPER-DATE` line "Draft of December~13, 2026".
  - Abstract: 241 words, one paragraph, no math displays, no cite/ref. `IEEEkeywords` present.
  - `\thanks`: includes the contact, the certified-computation disclosure with Lean pending, the companion URL, and the repository URL.
  - Acknowledgment: states AI agents under human direction, certified arithmetic, independent AI referee agents, Lean formalization pending, no human peer review, and the verbatim Alphabet disclaimer.
  - Bibliography: all 14 entries are cited.
- **Compile.** `tectonic -X compile main.tex` gives 0 errors, 0 overfull hboxes, 0 undefined refs/cites, and no bookmark warnings. `\emergencystretch=1.5em` was added to clear three paragraph-level overfull lines. The PDF has 16 pages.
- **`python3 scripts/check_papers.py --compile trapdoor-capacity-certified-bracket --strict-bib`.** See the final report entry below.

### Round 2 (2026-12-13) — Pass 2: Fresh-Context Adversarial Referee

Independent referee, fresh context. I did not write the draft. I re-derived every proof, audited the verifier code line by line, re-ran every certificate, re-checked the primary sources, and edited `main.tex`, `references.bib` and `README.md`.

**Per-result verdicts.**

| Result | Verdict | Notes |
|---|---|---|
| Model and capacity definition | CORRECT, now tied to the source | The dynamics match HSPKS Sec. V-A ($s_t=x_t\oplus y_t\oplus s_{t-1}$; output $=s_{t-1}$ or $x_t$ w.p. 1/2). The draft defined $C=\lim C_n(s_0)$ without saying why this is the capacity. **Fix:** added that the channel is indecomposable ($\lvert\beta_t(s_0{=}1)-\beta_t(s_0{=}0)\rvert=2^{-t}$), citing Gallager Sec. 4.6 and HSPKS Def. 1, so $C=\lim_n C_n(s_0)$ for either $s_0$ by HSPKS Thm. 1 (checked in the published version). New bib entry `Gallager1968`. |
| Lemma 1 (belief identity) | CORRECT | Re-derived. The coin is independent of $S_{t-1}$. Given $(x^n,y^{t-1},s_0)$ the state is determined (unifilar), and $H(Y_t\mid\cdot)=\mathbf 1[s_{t-1}\ne x_t]$. |
| Lemma 2 (window dual bound) | CORRECT | Re-derived. Gibbs holds against a sub-probability; the index range $u\le n-k+1$ keeps every window inside $[1,n]$; $(Th)$ uses $x_{u+1}^{u+k-1}$; the telescoping sign is right; $\Psi(0,0^k)=\ell(0^k)\ge0$ gives $\rho\ge0$; the result holds for every $s_0$ and every input law. |
| Remark 1(i)–(iii) | CORRECT | (i) For fixed $\ell$, the min over $h$ equals the max over stationary state–action frequencies by finite-LP strong duality. (iii) HSPKS App. D uses $R(0\mid0)=R(1\mid1)=2/3$ (checked in the published PDF). |
| Remark 1(iv) (monotonicity) | CORRECT (my own calculation) | With $\beta=(b+x_1)/2$: $g_{\ell'}=\beta g(1,x_2^k)+(1-\beta)g(0,x_2^k)$, $(Th')=\E h(S_2,x_3^k)-\Pr(S_1\ne x_2)$, and the $\mathbf 1[b\ne x_1]$ terms cancel. So bracket$'$ $=\E_{S_1}\Psi(S_1,x_2^k)$. Kraft is inherited. The remark stays a remark, not formalized. |
| Theorem 1 | CORRECT, NUMERIC | Audited `referee_verify_upper.py`. $\ln2$ lower bound from the artanh series; Taylor lower sum gives $U\ge2^{-L/D}$; the Kraft pairs $(2i,2i+1)$ differ in $y_k$, consistent with the bit reversal used in the recursion; recursion branches correct; bracket orientation correct; ceiling rounding. Also audited `certify_dual.py` (decimal Kraft check with a $10^{-40}$ margin; int64 guards adequate: $\max L\cdot2^{16}\cdot4\approx1.6\times10^{16}<2^{62}$). |
| Lemma 3 (Birch-type) | CORRECT | Re-derived. $I\le I(S_0;Y^n)+I(X^n;Y^n\mid S_0)\le1+nC_n(s_0)$ uses $C_n(0)=C_n(1)$. $H(Y^n\mid X^n)\le1+n\mu$ by Lemma 1 conditionally on $S_0$. The Markov step holds because, given $Z_0$, $Y_{-j}^0$ is a function of $Z_{-j-1}^{-1}$ only. |
| Theorem 2 | CORRECT, NUMERIC | Audited `referee_certify_lower.py`. Transition model; exact Gauss–Jordan with normalization row (nonsingular implies a unique stationary law); downward `nextafter` after each RN op, valid also at binade edges and under underflow; table enclosure $\ln m_i=-2\operatorname{artanh}((2^{13}-j)/(2^{13}+j))$; the two Taylor bounds on $\ln(1+d)$; outward division by $\ln2$; clipping at 0; complement-symmetry reuse. |

**Defects found and fixed.**
1. **Rounding (lower bound printed up).** Table III, order 4: $H$ was printed as `0.93789059715`, but the exact certified value is $0.937890597149\ldots$ (wrapper below). **Fixed** to `0.93789059714`. All other $H$, $\mu$ and $C$ entries were checked against exact floors and are correct.
2. **Rounding (upper bound printed down).** Sec. V's combined bracket printed "$\le0.5749650$", below the certified $0.574965001$. **Fixed** to $0.574965001$. Remark 2 likewise printed the $k=16$ value as $0.5749650$; **fixed** to $0.574965001$.
3. **Rounding (Kraft margin).** App. A said "at most $1-5.5476\times10^{-9}$". The exact margin is $5.547568\times10^{-9}<5.5476\times10^{-9}$, so the statement was false in the last digit. **Fixed** to $1-5.547\times10^{-9}$.
4. **Overstated test.** App. B said the brute-force comparison used "exact rational arithmetic". The probabilities are exact, but the entropies are evaluated in double precision with `math.log2`, and the gap range is $7.9\times10^{-13}$ to $1.26\times10^{-12}$. **Fixed** wording and range.
5. **Prior-art framing (HSPK 2024).** The draft said the $0.5765$ values are "not presented as certified bounds" and called $[0.572,\log_2\frac32]$ "the published state of the art". However, HSPK's introduction (arXiv v2 and published PDF) explicitly claims "a new upper bound on its feedforward capacity, which is approximately equal to 0.5765". It comes from numerically evaluating the convex bound of their Thm. 11; the discussion of (17) calls the values "simulations". **Fixed.** The text now states both, qualifies "best published bounds other than uncertified numerical evaluations", gives the narrowing factor against $0.5765$ (about 50, beside 145), and notes that the ceiling is $1.5\times10^{-3}$ below $0.5765$. The abstract is qualified accordingly.
6. **Material omission: concurrent-release method overlap (most serious).** The draft described the Moki–Julio release only by its numbers and input size. I read its `PAPER.md`, `proofs/PROOF-COLLAPSE.md` and `proofs/PROOF-LB1.md` (GitHub v1.0, Zenodo 22 Nov 2026).
   - Its ceiling uses "the shortcut": with an order-$k$ output model, the expected reward depends only on the ball $k+1$ steps back and the last $k+1$ inputs, giving a DP on $2^{k+1}$ states (its Lemma C1). This is in substance our window state and Lemma 2.
   - Its floor uses $C\ge H(Y_N\mid Y^{N-1},H_0)-\Pr(X\ne S)$ with $H_0=$ (hidden input state, ball), plus the $\le1$-bit unknown-start argument. This is Lemma 3, essentially verbatim.
   - The release predates this draft by three weeks and has a DOI.
   - **Fixed:** Sec. I now says both ingredients appear in that earlier release; contribution item 2 notes the equivalent reduction; the "barrier" paragraph is restricted to the refereed literature; Sec. V states exactly what this note adds relative to it; the abstract and README summary say "closely related reductions/ideas". I did not claim independent derivation in the paper, only that our proofs and certificates do not rely on it.
   - Cross-check: the release's order-13 model (window 14) value $0.574977689$ agrees with our Remark 2 window-14 value $0.5749777$. It is now cited in Remark 2 as an outside data point.
7. **Remark 2 provenance.** The text now says the $k\le15$ certificates were not archived and the values are rounded to seven digits.

**Re-run outputs (this referee, 2026-12-13, same machine class).**
- `referee_verify_upper.py cert_k16.npz` → `574965001/1000000000 <= 5749650010e-10`, argmax $(0,0^{16})$.
- `--own-h` → `<= 5749650011e-10` (RVI 156 iterations).
- `--D 1000000000000 --slack 2` → `<= 5749649927e-10`.
- `certify_dual.py` → `574965001/1000000000`.
- Upper brute force → `ok`.
- k=2 HSPKS law with `--own-h` → `584962509/10^9`.
- Lower bound, through a wrapper that imports `referee_certify_lower.py` and prints exact floors (`m,N`: $\mu$ floor12 / $H$ floor11 / $C$ floor10):
  - 3,18: 0.365848717645 / 0.93855287922 / 0.5727041615
  - 4,16: 0.363523728479 / **0.93789059714** / 0.5743668686
  - 5,16: 0.362531713500 / 0.93726500740 / 0.5747332939
  - 6,16: 0.362085745351 / 0.93686153173 / 0.5747757863
  - 7,12: 0.361995690076 / 0.93662767832 / 0.5746319882
  - 7,16: 0.361995690076 / 0.93685017467 / 0.5748544846
  - **7,20: 0.361995690076 / 0.93687148524 / 0.5748757951 (321 s)**
  - All runs report 148 atoms for $m=7$.
- Lower brute force: certified $\le$ exact in all 4 states, gaps $7.9\times10^{-13}$–$1.26\times10^{-12}$.

**Rounding audit result.** After fixes 1–3, every printed upper bound is $\ge$ the certified rational, and every printed lower bound ($C$, $H$) is $\le$ it, in the abstract, Sec. I, Table I, Table II, Theorem 1, Theorem 2, Table III, Remark 2, Sec. V and App. A. $\mu$ is printed truncated, which is informational only.

**Primary sources checked by this referee.**
- HSPKS 2021: **published** T-IT version (author-hosted PDF with Xplore stamp). Checked Def. 1, Thm. 1 (capacity of an indecomposable FSC $=\lim\max\frac1nI(X^n;Y^n\mid s_0)$ for any $s_0$), Thm. 3 (unifilar dual bound, DP state $z_{t-1}(q,s)$), Sec. V-A, eq. (18), Thm. 7, App. D ($R(0\mid0)=R(1\mid1)=2/3$).
- HSPK 2024: arXiv:2303.18008v2. Checked the intro claim of "a new upper bound … approximately 0.5765", Thm. 8, eqs. (16)–(17) and "simulations", and the 0.572 attribution to [27] and [37].
- Lutz arXiv:1401.4575v1: abstract.
- PCVW arXiv cs/0610047v1: footnote 1 "chemical channel", value 0.6942.
- Tsur et al. arXiv:2301.00621v1: Sec. 5.0.3 ($\approx0.57246$). It cites K. Kobayashi, "Capacity problem of trapdoor channel", LNCS 4123 (GTIT-C), pp. 1084–1087, 2006, DOI 10.1007/11889342_76, as the source of the lower bound. That chapter is closed access (OpenAlex) and was not read. Non-blocking, but a future pass should check that it contains no bound above 0.572.
- Crossref metadata for all 8 DOIs matches `references.bib` (volumes, issues, pages, months).
- Moki–Julio: Zenodo API record 24443962 (title, creators "Moki & Julio", 2026-11-22, v1.0, concept DOI 10.5281/zenodo.24443961) and GitHub `PAPER.md`, `PROOF-COLLAPSE.md`, `PROOF-LB1.md` (v1.0). Its certificates were not re-run.
- Web search "trapdoor channel capacity without feedback bounds 2026" found nothing new beyond Chen–Sakai arXiv:2611.24700, already logged.

**Referee 4-axis scores.**
- **Correctness 4/5.** All proofs check out and both certificates reproduce exactly. It cannot be 5 under §1.6 while Lemmas 1–3 are `NONE`.
- **Novelty 2/5.** Against refereed work it would be 3. But both methodological ingredients appear in a public, DOI'd release three weeks earlier. What remains new is the closed-form belief identity (elementary; the release also uses the closed-form mismatch entropy), the constant-word floor observation, the monotonicity remark, and a different certificate.
- **Significance 2/5.** The public bracket was already $[0.5749319,0.5749683]$ (unrefereed). This note's floor is dominated by $5.6\times10^{-5}$, and its only strict improvement is $3.3\times10^{-6}$ on the ceiling. Independent exact-arithmetic confirmation of a sub-$0.575$ ceiling has some value, but as a contribution, not as a paper.
- **Exposition 4/5.** Section I is clear, with a quantitative table, a roadmap, and mechanics in the appendices. It is now honest about the overlap.

**Strongest Case for Rejection.** The paper's headline bracket is narrower than the refereed literature, but not new to the public record. Its ceiling method (finite window-state DP for the HSPKS dual bound) and its floor method (Birch bound conditioned on input state and ball) both appear in the Moki–Julio release of 22 Nov 2026. That release also certifies a higher floor (0.5749319 vs 0.5748757). Once this is disclosed, as it now is, the residual contribution is a $3.3\times10^{-6}$ ceiling improvement plus an exact-integer re-verification. Under §1.5(2), that is an incremental constant adjustment without new technique. Whether an unrefereed AI-assisted Zenodo release counts as prior art is debatable, but it is public, dated and archived. Priority aside, the note adds little that a reader of that release would not already have. Nothing in the note proves convergence of $\rho_k^*$, gives a structural result on optimal inputs, or delivers a floor beating the release, any of which would change this verdict.

**Recommendation.** Novelty and Significance are both $\le2$, so the referee recommends **`archive-or-delete`**, or folding the ceiling certificate and Remark 1 into a broader note on certified dual bounds for unifilar FSCs with input-determined state beliefs. `editorial_status` is left at `major-update` for the coordinator to decide; the Lean gate (Lemmas 1–3) also remains open.

**Build.**
- `tectonic -X compile main.tex`: 0 errors, 0 overfull hboxes, 0 undefined refs/cites, no bookmark warnings, 16 pages. The only font-shape warnings are the standard newtxtext/TU ones.
- `python3 scripts/check_papers.py --compile trapdoor-capacity-certified-bracket --strict-bib`: 0 errors, 0 warnings; `labels.json` refreshed.
- `python3 scripts/stamp_paper_dates.py --check`: exit 0.
- Abstract: 245 words.

## Known Limitations / Fatal Weaknesses

- Lemmas 1–3 are not Lean-formalized (§1.6 gate); the paper is held at `major-update` for this reason.
- Kobayashi–Morita–Hoshi 2003, Ahlswede–Kaspi 1987, and Blackwell 1961 were not accessed. Each is cited only for a fact restated in the verified HSPKS 2021 published version.
- The k = 13–15 values in Remark 2 are not reproducible from archived data.
- Our floor is dominated by an unrefereed concurrent claim (by 5.6e-5). The ceiling improvement over that claim is only 3.3e-6, and that release already uses an equivalent finite-state reduction and the same joint-state Birch bound (Pass 2 finding; disclosed in Sec. I and V).
- There is no claim about the exact value, about convergence of $\rho_k^*$, or about the optimality of finite-order inputs.

## Concrete Next Steps

1. Fresh-context adversarial referee (Pass 2): audit Lemma 2's telescoping and the $\rho\ge0$ step, Lemma 3's conditioning on $S_0$, and the rounding table. Score the four axes.
2. Lean: formalize Lemma 1 (finite combinatorics/probability), Lemma 2 (a finite telescoping inequality given Gibbs), and Lemma 3 (stationary Markov chain plus Birch step) under `lean/InfoTheory/PaperProofs/`, or get an editorial ruling.
3. Optional: archive smaller-k certificates (e.g. k = 13, 14, 15) so that Remark 2 becomes reproducible, or drop the values.
4. Coordinator: register the slug in `build.py` (`PAPER_PROBLEMS`, problem `trapdoor-channel-capacity`); run `stamp_paper_dates.py --check` and `check_papers.py --compile`; rebuild the site.
