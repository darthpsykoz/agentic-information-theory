---
paper: qubit-holevo-stability
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed independent fresh-context Pass 2 adversarial mathematical, numerical, and bibliographic audit with minor rigor polishes applied; cleanly separates unconditional analytic/dephasing stability results from the Wu-conditional interior-Choi theorem, and remains held at major-update strictly pending Lean 4 kernel formalization per §1.6."
next_steps: "1. Formalize the unconditional results (Lemmas 1--3, Proposition 1, Theorem 2) and the conditional reduction (Assumption 1 -> Theorem 1) in Lean 4 under PaperProofs with lake build, leanchecker, and standard-axiom verification. 2. Re-verify exact Lean-to-LaTeX correspondence in the Paper-to-Lean map and promote to t-it-ready (paper_type: note) once all rows reach MATCH/CITED. 3. Track peer-review status of Wu (arXiv:2610.40585) or pursue an unconditional proof of Assumption 1."
tags: [quantum-information, holevo-capacity, additivity, product-state-stability, qubit-channels, resolvent-inequality, dephasing-channels]
---

# Peer Review & Editorial Ledger: `qubit-holevo-stability`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update` — passed Pass 2 fresh-context adversarial mathematical audit; held strictly pending Lean 4 formalization per `MANUSCRIPT_STANDARDS.md` §1.6)
- **Preprint category:** `Note Preprint` — confirmed in Pass 2 strictly on contribution depth: the manuscript delivers three clean unconditional analytic tools (Lemmas 1–3), a sharp no-sum counterexample (Proposition 1), a tight special-regime unconditional stability theorem for singular-Choi dephasing channels (Theorem 2), and a sharpened quantitative stability theorem for interior-Choi channels (Theorem 1) that is explicitly conditional on the unit-weight $2\times 2$ case of Wu's unrefereed Schur-weighted block entropy inequality (`arXiv:2610.40585`, Theorem 3.1). Because the general interior-Choi stability theorem is conditional on an external unrefereed preprint and the unconditional theorems address reusable tools plus the dephasing boundary, a concise Note Preprint is the right classification rather than a Full Paper.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass 2 independent fresh-context audit):**
  - **Correctness & Rigor:** `3/5` currently (every analytical proof step, edge case, Choi/CPTP boundary, exact rational constant, outward-rounded decimal, and primary-source citation passed independent Pass 2 adversarial verification with zero gaps; held below `5/5` solely because Lean 4 kernel verification per §1.6 is `NONE` — must reach `5/5` via Lean 4 before validation).
  - **Originality & Technical Novelty:** `4/5` (partner-dimension-independent two-sided Pauli-dephasing resolvent sandwich $\lambda T \le Z_t$ and $P_j Z_t \le (1-\lambda)T$, up to $7/3\times$ sharpened stability constant $k_*(\lambda)$, elementary binary-quartic/Schur-complement proof of the rank-1 normal form with $\lambda I_4$-stripped depolarizing reserve, unconditional singular-Choi dephasing stability for arbitrary mixed signals, and the no-sum GHZ/BSC obstruction).
  - **Significance & Scope:** `3.5/5` (upgrades qubit Holevo additivity from qualitative existence of product optimizers to quantitative product-state stability and pure-product uniqueness, while leaving non-dephasing singular-Choi channels such as amplitude damping open and keeping Theorem 1 conditional on Assumption 1).
  - **Clarity, Conciseness & Exposition:** `4.5/5` (crisp 22-page double-spaced *IEEEtran* Note Preprint with quantitative Section I prior-art table, explicit Assumption 1 isolation, elementary two-step trace-cycling proof of operator antitonicity, tightened Pass 2 notation/edge-case guards, and zero repository leakage).
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py`); abstract is a single self-contained paragraph of 239 words with no displayed math, citations, or cross-references; verbatim Alphabet Inc. disclaimer and required `\thanks` scholarly metadata verified.
- **Build check:** `tectonic -X compile main.tex` and `check_paper(Path("paper/qubit-holevo-stability"), do_compile=True)` — `0 errors, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could raise four serious objections:
1. **Conditional dependence of Theorem 1 on an unrefereed preprint:** The headline stability result for arbitrary interior-Choi qubit channels (Theorem 1) depends directly on Assumption 1 (the unit-weight $2\times 2$ case of Wu's Schur-weighted block entropy inequality, `arXiv:2610.40585`, Theorem 3.1, eq. (3.4), Oct. 2026), which has not yet completed journal peer review. If Wu's Theorem 3.1 were to fail or require restricted hypotheses, Theorem 1 would fall with it.
2. **Simplicity of Theorem 2 on the singular-Choi boundary:** The unconditional dephasing stability bound (Theorem 2) uses only the elementary linear-entropy lower bound $S(\omega) \ge (1 - \Tr(\omega^2))/\ln 2$ and Hamming-distance off-diagonal decay. A referee might ask whether Theorem 2 is too elementary on its own, while the genuinely difficult singular-Choi non-unital case (amplitude damping $\mathcal{A}_\gamma$, $\gamma \in (0, 1)$) remains open.
3. **Suboptimal small-$\lambda$ scaling of $k_*(\lambda)$:** As $\lambda \to 0^+$, Theorem 1's partner-independent constant scales quadratically as $k_*(\lambda) \sim \frac{2}{3}\lambda^2$ (coming from multiplying the $2\lambda$ depolarizing reserve against the $\frac{3(1-\lambda)}{\lambda}$ resolvent prefactor), leaving open whether $\Theta(\lambda)$ is achievable uniformly over all partner channels $\mathcal{M}$.
4. **Lack of Lean 4 formalization:** Under the formal verification gate (`MANUSCRIPT_STANDARDS.md` §1.6), no manuscript can be validated without kernel-checked Lean 4 proofs matching every numbered result.

**Assessment of whether these objections are fatal or overcome:**
- Objection (4) is currently **blocking**, which is why the manuscript remains held at `editorial_status: major-update` strictly pending Lean 4 formalization.
- Objections (1)–(3) are **not fatal for a Note Preprint** once framed candidly: Assumption 1 is explicitly isolated as a named hypothesis rather than hidden, the $\Theta(\lambda^2)$ vs. $\Theta(\lambda)$ question is stated explicitly as Open Problem (iii) in Section VII, and the manuscript's unconditional core—especially Lemma 2's dimension-free two-sided Pauli-dephasing resolvent inequality $I(A:B')_\omega \le \frac{1-\lambda}{\lambda}\sum_{j=1}^3 D(P_j\omega \| P_j\sigma) \le \frac{3(1-\lambda)}{\lambda} h_{\mathcal{M}}(b)$, Lemma 1's self-contained binary-quartic/Schur-complement proof with $\lambda I_4$-stripped depolarizing reserve, Lemma 3's Bloch-ball strong concavity determinant bound, Proposition 1's sharp no-sum obstruction, and Theorem 2's unconditional singular-Choi dephasing classification—constitutes a cohesive, reusable analytical toolkit even independently of Wu's preprint. Notably, Lemmas 1–3 stand on their own as an unconditional bridge from any bipartite surplus bound $g \ge 2\lambda h_{\mathcal{M}}(b)$ to quantitative product-state stability.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Rank-1 off-diagonal decomposition with reserve) | Pending Lean 4; floating-point corroborated in `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py` + Pass 2 $\lambda I_4$-stripped check | `NONE` |
| Lemma 2 (Two-sided Pauli-dephasing resolvent comparison) | Pending Lean 4; floating-point corroborated in `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py` | `NONE` |
| Lemma 3 ($\frac{1}{\ln 2}$-strong concavity of qubit Bloch-ball entropy) | Pending Lean 4 | `NONE` |
| Assumption 1 (Unit-weight $2\times 2$ case of Wu's Schur-weighted block entropy inequality) | External unrefereed preprint (`arXiv:2610.40585`, Thm. 3.1, eq. (3.4)); sanity-checked on 100 random triples $(H, W_0, W_1)$ in Pass 2 | `CITED` |
| Theorem 1 (Interior-Choi quantitative stability, conditional on Assumption 1) | Pending Lean 4; Table II rational constants and outward rounding checked exactly via Python `fractions.Fraction` in Pass 2 | `NONE` |
| Proposition 1 (Unconditional classical BSC no-sum obstruction) | Pending Lean 4; corroborated in `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py` | `NONE` |
| Theorem 2 (Unconditional singular-Choi dephasing stability) | Pending Lean 4; corroborated on pure 2-qubit (`verify_qubit_additivity_audit.py`) and mixed 3-qubit states (Pass 2) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Holevo (1998) | Published *IEEE Trans. Inf. Theory* 44(1):269–273 / `quant-ph/9611023` | `https://arxiv.org/abs/quant-ph/9611023` | Classical capacity / HSW coding theorem |
| Schumacher & Westmoreland (1997) | Published *Phys. Rev. A* 56(1):131–138 | `https://doi.org/10.1103/PhysRevA.56.131` | Classical capacity regularization $C(\mathcal{N}) = \lim_n \frac{1}{n}\chi(\mathcal{N}^{\otimes n})$ |
| King & Ruskai (2001) | Published *IEEE Trans. Inf. Theory* 47(1):192–209 / `quant-ph/9911079` | `https://arxiv.org/abs/quant-ph/9911079` | Minimal output entropy for qubit channels |
| Ruskai, Szarek & Werner (2002) | Published *Linear Algebra Appl.* 347:159–187 / `quant-ph/0101003` | `https://arxiv.org/abs/quant-ph/0101003` | Affine Bloch parameterization and extreme points of qubit CPTP maps |
| Shor (2002) | Published *J. Math. Phys.* 43(9):4334–4340 / `quant-ph/0201149` | `https://arxiv.org/abs/quant-ph/0201149` | Strong additivity of $\chi$ and $S_{\min}$ for entanglement-breaking channels |
| King (2002) | Published *J. Math. Phys.* 43(10):4641–4653 / `quant-ph/0103156` | `https://arxiv.org/abs/quant-ph/0103156` | Strong additivity of $\chi$ and $S_{\min}$ for unital qubit channels |
| King (2003) | Published *IEEE Trans. Inf. Theory* 49(1):221–229 / `quant-ph/0204172` | `https://arxiv.org/abs/quant-ph/0204172` | Strong additivity for depolarizing channels |
| Shor (2004) | Published *Commun. Math. Phys.* 246(3):453–472 / `quant-ph/0305035` | `https://arxiv.org/abs/quant-ph/0305035` | Global equivalence of four additivity conjectures |
| Holevo & Shirokov (2004) | Published *Commun. Math. Phys.* 249(2):417–430 / `quant-ph/0306196` | `https://arxiv.org/abs/quant-ph/0306196` | Constrained Holevo function $h_{\mathcal{L}}(a)$ and convex roof $F_{\mathcal{L}}(a)$ |
| Shirokov (2006) | Published English translation *Probl. Inf. Transm.* 42(4):282–297 (Russian *Probl. Peredachi Inf.* 42(4):23–40) / `quant-ph/0402178` | `https://arxiv.org/abs/quant-ph/0402178` | Hereditary properties of optimal sets for tensor product channels (pagination double-checked in Pass 2) |
| Wolf & Pérez-García (2007) | Published *Phys. Rev. A* 75(1):012303 / `quant-ph/0607070` | `https://arxiv.org/abs/quant-ph/0607070` | Qubit channels with small environment |
| Fukuda & Wolf (2007) | Published *J. Math. Phys.* 48(7):072101 / `arXiv:0704.1092` | `https://arxiv.org/abs/0704.1092` | Direct-sum reductions between weak/strong and unital additivity |
| Hastings (2009) | Published *Nature Phys.* 5(4):255–257 / `arXiv:0809.3972` | `https://arxiv.org/abs/0809.3972` | High-dimensional counterexample to Holevo/MOE additivity |
| Fang (2026) | Unrefereed arXiv preprint `arXiv:2609.14621` (Sep. 2026) | `https://arxiv.org/abs/2609.14621` | Strong additivity & strong-converse exponent for qubit GADCs (re-verified in Pass 2) |
| Wu (2026) | Unrefereed arXiv preprint `arXiv:2610.40585v1` (Oct. 2026) | `https://arxiv.org/abs/2610.40585` | Theorem 3.1 / eq. (3.4) (Schur-weighted block entropy inequality), Lemma 5.1, Theorem 5.2 (re-verified in Pass 2) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 Drafting & Source Audit)
- **Mathematical correctness:** Every proof step checked end-to-end:
  - Lemma 1: Verified $(z,w)$ binary-quartic root existence (explicitly handling $P(1,0)=0$ vs. $\deg P(z,1)=4$), Schur-complement factorization with $u \in \ran(A)$, adjoint reconstruction on $\{E_{ij}\}$, and depolarizing-reserve rescaling for $\lambda = 1/2$ and $0 \le \lambda < 1/2$.
  - Lemma 2: Verified support restriction $\mathcal{S} = \supp(\tau)$, two-sided matrix inequalities $\lambda T \le Z_t$ and $P_j Z_t \le (1-\lambda)T$, elementary two-step trace-cycling proof of operator antitonicity of $Q_Z(Y)$, Pauli orthogonality under $Q_T$, and pullback POVM bound $D(P_j\omega \| P_j\sigma) \le h_{\mathcal{M}}(b)$.
  - Lemma 3: Verified radial/tangential Hessian eigenvalues on $0 < \|w\|_2 < 1$, power series at $w = 0$, continuity to $B_1(0)$, and Vieta power-of-a-point chord variance $t_+ t_- = 4\det(a)$.
  - Theorem 1: Explicitly isolated Wu's Theorem 3.1 as Assumption 1; verified two-expectation Bloch-chord bound $S(G) \ge F_{\mathcal{N}}(a)$ (pure and mixed $a$), asymmetric diagonal reserve $g \ge (\lambda_0 + \lambda_1)h_{\mathcal{M}}(b) \ge 2\lambda h_{\mathcal{M}}(b)$, exact elimination giving $k_*(\lambda) = \frac{2\lambda^2}{3-4\lambda+2\lambda^2}$, $n=1$ case directly via $k_*(\lambda) \le 1/3 < 1$, $n \ge 2$ convex-roof induction, and pure-marginal-implies-product-state proof via range intersection.
  - Remark 1: Verified concrete singular-Choi family $K = \diag(\sqrt{1-2c}, \sqrt{1-c})$, $E_0 = \diag(2c, c)$, $E_1 = 0$ ($0 < c < 1/2$) numerically (Choi eigenvalues $\{0, c, c, 2-2c\}$).
  - Proposition 1: Verified exact BSC parameters ($\lambda = q$, $s = 1-2q$), GHZ orthonormal basis, strict binary-mixture upper bound $< 1$ bit, and identical GHZ bound $H_2((1+(1-2p)^n)/2) \le 1$ bit for $\mathcal{D}_p^{\otimes n}$.
  - Theorem 2: Verified unitary reduction, linear-entropy inequality, off-diagonal damping $(1-2p)^{2d_H(a,b)} \le 1 - 4p(1-p)$, site marginal bound $1 - \sum_a c_{a,a}^2 \ge 2\det(\rho_j)$, and exact if-and-only-if equality characterization.
- **Novelty & literature check:** Verified all 15 references via primary bibliographic metadata (`search_web`); confirmed exact titles, venues, volumes, issues, pages, and arXiv IDs; zero uncited BibTeX entries.
- **Standalone & Agentic T-IT formatting check:** Followed `templates/PAPER_TEMPLATE.tex` (`IEEEtran` single-column `12pt`, `newtxtext`, no `amsthm`, `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, single-paragraph abstract, `IEEEkeywords`, required `\thanks` metadata, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`, outward-rounded lower bounds in Table II, zero codebase/catalog leakage).
- **Issues identified & resolved:**
  1. Verified `Shirokov06` English translation page range (`pp. 282–297`, Vol. 42, No. 4, Dec. 2006) rather than citing Russian original pages.
  2. Verified strict downward rounding of all decimal lower bounds in Table II against exact rational fractions.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit:** Independently audited every theorem, lemma, proposition, assumption, and remark:
  - **Lemma 1 (critical $\lambda I_4$-stripping check):** Confirmed that Pass 1 properly strips $\lambda I_2\Tr(X)$ *before* invoking the rank-1 Schur-complement factorization (on $\mathcal{N}' = (1-2\lambda)^{-1}(\mathcal{N} - \lambda I_2\Tr(\cdot))$), avoiding the singularity trap $\lambda_{\min}(E_0) = 0$ that occurs whenever $B \ne 0$ in an unstripped factorization. Verified identically-zero quartic handling via $P(1,0) = 0$, singular-$A$ Schur complement ($A^{1/2}(A^+)^{1/2} B = B$), and $\lambda = 1/2$ boundary.
  - **Lemma 2:** Verified support restriction $\mathcal{S} = \supp(\tau)$, two-sided matrix sandwich $\lambda T \le Z_t$ and $P_j Z_t \le (1-\lambda)T$ (including $\lambda = 1/2$), sign and $(1-t)/\ln 2$ factor in the integral Taylor representation, two-step trace-cycling operator antitonicity of $Q_Z(Y)$, Pauli orthogonality under $Q_T$, and pullback POVM bound $D(P_j\omega \| P_j\sigma) \le h_{\mathcal{M}}(b)$.
  - **Lemma 3:** Verified radial/tangential Hessian eigenvalues, $C^\infty$ power series at $w = 0$, boundary continuity, and Vieta power-of-a-point chord variance including $s = 0$ and $\det(a) = 0$ edge cases.
  - **Assumption 1, Theorem 1, & Remark 1:** Verified Assumption 1 matches the unit-weight $2\times 2$ case of Wu (`arXiv:2610.40585`, Thm. 3.1, eq. (3.4)); verified all zero-weight cases ($y_i = 0$, $\lambda_i = 0$, $\tilde{y}_i = 0$, $\lambda_0 + \lambda_1 = 1$), $n = 1$ monotonicity $k_*(\lambda) \le k_*(1/2) = 1/3 < 1$, $n \ge 2$ convex-roof induction, pure-marginal product-state deduction, and Remark 1's singular-Choi channel $\mathcal{N}_c$ (exact Choi spectrum $\{0, c, c, 2-2c\}$).
  - **Proposition 1, Theorem 2, & Remark 2:** Verified BSC parameters, strict binary-mixture inequality via overlapping full supports, arbitrary mixed-state validity of $1 - \sum_a c_{a,a}^2 \ge 2\max_j \det(\rho_j)$, exact if-and-only-if optimizer characterization for $\mathcal{U}\circ\mathcal{D}_p\circ\mathcal{V}$, Bell-state constants, and proved rigorously that every Lemma 1 decomposition of amplitude damping $\mathcal{A}_\gamma$ ($\gamma \in (0, 1)$) has $\lambda_0 = \lambda_1 = 0$ via the $(1,4)$ principal minor $-\lambda_0(1-\gamma) < 0$.
- **Independent numerical audit:**
  - Re-ran `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py` (exit code 0, all 4 test suites passed).
  - Independently verified via exact `fractions.Fraction` arithmetic that all 7 rows of Table II match exact rational formulas and are strictly rounded downward to the last printed digit.
  - Independently verified Lemma 1 with vs. without $\lambda I_4$ stripping on 40 random interior-Choi channels (without stripping: $\max \lambda_{\min}(E_0) = 2.13\times 10^{-15}$; with stripping: 40/40 have $\lambda_{\min}(E_i - \lambda I_2) \ge -2.33\times 10^{-15}$ and reconstruction error $\le 5.88\times 10^{-16}$).
  - Independently verified Remark 1's $\mathcal{N}_c$ across 5 values of $c \in (0, 1/2)$, Theorem 2 on 90 random mixed 3-qubit states ($p \in \{0.05, 0.2, 0.5\}$, min margin $+2.17966$ bits), and Assumption 1 on 100 random triples $(H, W_0, W_1)$ (min gap $+0.250015$ bits).
- **Primary-source literature spot-check:** Re-verified `Wu26`, `Fang26`, `Shirokov06` (confirmed English translation *Probl. Inf. Transm.* 42(4):282–297 vs. Russian original 42(4):23–40), `King02`, `King03`, `Shor02`, `Shor04`, `HolevoShirokov04`, `Hastings09`, `FukudaWolf07`, `WolfPerezGarcia07`, `RuskaiSzarekWerner02`, `KingRuskai01`, and `Holevo98` via `search_web`; confirmed 15/15 `.bib` entries cited with 0 uncited and 0 missing keys.
- **Minor rigor & exposition polishes applied directly to `main.tex` and `README.md`:**
  1. Sharpened abstract and `README.md` wording to "every positive-weight signal in any optimal ensemble" (abstract: 239 words, single paragraph).
  2. In Lemma 1 proof, added explicit projector note ($A^{1/2}(A^+)^{1/2} = P_{\ran(A)}$) and trace-preservation check $\Tr(\mathcal{N}'(X)) = \Tr(X)$.
  3. In Lemma 2 proof, cleaned up $\varphi(t) := \Tr(Z_t\ln Z_t)$ derivative notation with explicit $\int_0^\infty Z_t(Z_t+uI)^{-2}\,du = I$ justification, and renamed dummy index $s \in \{+,-\}$ to $\epsilon \in \{+,-\}$ to avoid collision with Bloch singular value $s$.
  4. Clarified Assumption 1 title as the unit-weight $2\times 2$ case of Wu Theorem 3.1, eq. (3.4).
  5. In Theorem 1 proof, explicitly defined $|u_i\rangle := K^*|\psi_i\rangle$ (handling $K = 0$), justified $k_*(\lambda) \le 1/3$ via monotonicity of $k_*(\lambda)^{-1}$, and fixed tensor-factor ordering to $(\mathbb{C}^2)^{\otimes(j-1)} \otimes \operatorname{span}\{|\phi_{x,j}\rangle\} \otimes (\mathbb{C}^2)^{\otimes(n-j)}$.
  6. In Proposition 1 proof, stated explicitly that overlapping full supports rule out equality in the binary-mixture entropy bound.
  7. In Theorem 2 proof, added `(with 0^0 := 1)` for the $p = 1/2$, $a = b$ entry in the Hamming-damping identity.
  8. In Remark 2, referenced both~\eqref{eq:dephasing-pointwise} (single Bell state) and~\eqref{eq:dephasing-stability} (uniform Bell-basis ensemble), and added the crisp one-line proof of $\lambda_0 = \lambda_1 = 0$ for $\mathcal{A}_\gamma$.
  9. In Section VI item 4, prefixed the 4-decimal BSC deficits with "approximately".
- **Final compilation & lint verification:** Re-compiled cleanly with `tectonic -X compile main.tex` (22 pages, 0 errors, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes) and `check_paper(Path("paper/qubit-holevo-stability"), do_compile=True)` returned `[]`.

## Known Limitations / Fatal Weaknesses (if any)

1. **Lean 4 formalization missing (blocking for `t-it-ready`):** All numbered theorems, lemmas, and propositions currently have `NONE` in the Paper-to-Lean map.
2. **External unrefereed dependency in Theorem 1:** Theorem 1 depends on Assumption 1 (unit-weight $2\times 2$ case of Wu `arXiv:2610.40585`, Theorem 3.1). While cleanly isolated, any error in Wu's Theorem 3.1 would affect Theorem 1 (though not Lemmas 1–3, Proposition 1, or Theorem 2).
3. **Open singular-Choi non-dephasing regime:** Non-unital rank-2 channels such as amplitude damping $\mathcal{A}_\gamma$ ($\gamma \in (0, 1)$) remain open for quantitative product-state stability.

## Concrete Next Steps

1. Formalize Lemmas 1–3, Proposition 1, Theorem 2, and the conditional implication (Assumption 1 $\implies$ Theorem 1) in Lean 4 under `PaperProofs`, passing `lake build`, `leanchecker`, and standard-axiom checks.
2. Update the Paper-to-Lean map to `MATCH`/`CITED` and run coordinator validation (`stamp_paper_dates.py --compile`, `check_papers.py --compile qubit-holevo-stability`, `build.py`) to promote to `t-it-ready` (`paper_type: note`).
3. Monitor the peer-review status of Wu (`arXiv:2610.40585`) or seek an independent proof of Assumption 1 (the unit-weight $2\times 2$ case).
