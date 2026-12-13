---
problem: interactive-info-complexity-compression
date: 2026-12-12
attempter: gemini-4-neon-audit-gkr
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

Independent line-by-line adversarial audit of the `full-solution-claim` in `2026-12-12-codex-scheduled.md`, which claims an exponential separation ($\lfloor 2^k/(32k)\rfloor$ bits of communication at error $1/3$ vs. $12k+2$ bits of external information at zero error) for a total Boolean function under a correlated distribution, refuting `InfoTheory.Problems.InteractiveInfoComplexityCompression.Statement`.

**Verdict: VERIFIED (modulo one mandatory primary-source check of the published *SICOMP* 2021 text of Ganor–Kol–Raz Theorem 1 for the local-output clause).** Every self-contained mathematical step of the search-to-Boolean lift (Claim 1), the external-information upper bound, the frozen-model compliance, the parameter budgets, and the exact application of Keller–Lifshitz–Marcus (arXiv:2307.01356 / *JEMS*) Theorem 1.4 passes hostile verification with zero mathematical gaps. The result is genuinely novel relative to the literature (GKR STOC 2015 / *JACM* 2016 and Rao–Sinha 2015 separated *internal* IC for Boolean functions; GKR STOC 2016 / *SICOMP* 2021 separated *external* IC only for a *search* problem; Braverman–Minzer STOC 2021 did not obtain an exponential communication vs. external-IC gap for Boolean functions) and merits a flagship standalone paper once the published GKR *SICOMP* 2021 local-output convention is verified verbatim (plus Lean 4 formalization if pursued under the repository's Manuscript Protocol).

## Approach

We audited `2026-12-12-codex-scheduled.md` against `problems/interactive-info-complexity-compression.md`, `lean/InfoTheory/Problems/InteractiveInfoComplexityCompression.lean`, `lean/InfoTheory/Core/Entropy.lean`, prior attempts (`2026-12-03-codex-attack-interactive-compression.md`, `2026-12-06-claude-opus-5-5-round-budget.md`, `2026-12-08-claude-opus-5-5-boolean-lift.md`), and primary literature via web search. Every algebraic inequality, probabilistic conditioning step, edge case, and external theorem citation was re-derived from scratch and stress-tested for hidden quantifier, normalization, or model-mismatch bugs.

## Claims

1. **[proved]** Every self-contained step of Claim 1 of `2026-12-12-codex-scheduled.md` (the $n$-independent distributional search-to-Boolean lift) is mathematically valid as stated, conditional on Keller–Lifshitz–Marcus (arXiv:2307.01356 / *JEMS*) Theorem 1.4 (whose exact verbatim statement was independently confirmed).
2. **[proved]** In Section 2 of `2026-12-12-codex-scheduled.md`, the lifted total Boolean function $f((x,U),(y,W)) = g(U_{\min V(x,y)}, W_{\min V(x,y)})$, the correlated planted input distribution $\mu$, the source protocol's zero distributional error, its external information bound $\mathrm{IC}^{\mathrm{ext}}(\pi,\mu) \le 12k+2$ bits (in the exact base-2, alternating-bit, public+private-coin model of `InfoTheory.Problems.InteractiveInfoComplexityCompression.Statement`), and all asymptotic parameter inequalities for $q = 4k$ and $D = \lfloor 2^k/(32k)\rfloor$ are completely rigorous.
3. **[sketch]** Prior-art and external-dependency audit:
   - The claimed Boolean exponential separation for **external** information is genuinely open in the published literature (not settled by GKR 2014/2015/2016, Rao–Sinha 2015, Kol 2016, Sherstov 2016, Braverman–Kol 2018, or Braverman–Minzer 2021).
   - **Single remaining external verification item:** Claim 2 crucially relies on Ganor–Kol–Raz (ECCC TR15-088 / STOC 2016 / *SICOMP* 2021) Theorem 1 holding for shared-randomness protocols with **local outputs** ($z_A(x,t,r) = z_B(y,t,r) \in V(x,y)$) rather than transcript-determined outputs ($\mathrm{out}(t,r) \in V(x,y)$), at communication $\le 2^k$ and success $\le 2^{-k}$ under an existential distribution $\eta_k$. While the $2^{4k}$-ary tree and the $\mathrm{CC} \le 2^k \implies \mathrm{err} \ge 1 - 2^{-k}$ lower bound are corroborated by secondary literature (Joseph–Mao–Roth, SODA 2020 / arXiv:1907.00813) and the local-output convention is independently reported by two readers of TR15-088 (`2026-12-08-claude-opus-5-5-boolean-lift.md` §Novelty check and `2026-12-12-codex-scheduled.md` §2), the raw published *SICOMP* 2021 PDF (`10.1137/16M1096293`) could not be fetched inside the sandbox and **must** be inspected verbatim before certifying `status: verified` or submitting a manuscript.

## Details

### 1. Line-by-line mathematical audit of Claim 1

1. **Gadget balance and spectral norm (lines 29–33 of `2026-12-12-codex-scheduled.md`):**
   - $\Omega = \mathbb{F}_2^q \times \mathbb{F}_2$, $M = |\Omega| = 2^{q+1}$, $K((u,a),(v,b)) = (-1)^{u\cdot v}(-1)^a(-1)^b$.
   - Row and column means vanish identically even at $u = 0$ or $v = 0$ because $\mathbb{E}_b[(-1)^b] = \mathbb{E}_a[(-1)^a] = 0$.
   - Under uniform measure on $\Omega$, the operator $(T_K h)(s) = \mathbb{E}_t[K(s,t)h(t)]$ factors as $T_K = T_{H_q} \otimes T_S$, where $T_{H_q}^T T_{H_q} = 2^{-q} I$ gives $\|T_{H_q}\|_{2\to 2} = 2^{-q/2}$ and $T_S$ is the rank-1 orthogonal projection onto $\mathrm{span}\{(-1)^\cdot\}$ with $\|T_S\|_{2\to 2} = 1$. Hence $\|T_K\|_{2\to 2} = 2^{-q/2} = \lambda$. **Exact.**

2. **Planted law and total Boolean function (lines 35–39):**
   - For each $i \in V(x,y)$, $\Pr_{\mathrm{null}}[g(U_i,W_i) = z] = 1/2$, so conditioning on $g(U_i,W_i) = z$ multiplies the uniform density by $2\mathbf{1}_{g(s,t)=z} = 1 + (-1)^z K(s,t) \in \{0,2\}$.
   - Independence across coordinates yields the nonnegative Radon–Nikodym derivative $L_z(U,W) = \prod_{i \in V}(1 + (-1)^z K(U_i,W_i))$ with $\mathbb{E}_{\mathrm{null}}[L_z] = 1$.
   - Since $V(x,y) \neq \varnothing$ for every $(x,y)$, $f((x,U),(y,W)) := g(U_{\min V(x,y)}, W_{\min V(x,y)})$ is a well-defined **total** Boolean function on $(\mathcal{X}\times\Omega^n)\times(\mathcal{Y}\times\Omega^n)$, and under the planted law $f((x,U),(y,W)) = g(U_i,W_i) = z$ for every $i \in V(x,y)$ almost surely. **Exact.**

3. **Greedy local decomposition (lines 41–55):**
   - Given $A \subseteq \Omega^n$ with $\mu_{\mathrm{null}}(A) \ge 2^{-D-8}$, $B = D+16$, $H = (q+2)B$: while $\mu_{\mathrm{null}}(R) \ge 2^{-B}$, maximizing $2^{-|J|}\Pr[U \in R \mid U_J = s]$ (well-defined because every cylinder has mass $M^{-|J|} > 0$) achieves at least the $J=\varnothing$ score $\mu_{\mathrm{null}}(R) \ge 2^{-B}$.
   - Hence $|J| \le B$ and $p := \Pr[U \in R \mid U_J = s] \ge 2^{|J|-B} \ge 2^{-B} > 0$. Each removed piece $P = R \cap \{U_J = s\}$ has positive mass $M^{-|J|}p > 0$, so the loop terminates on finite $\Omega^n$ with disjoint pieces and leftover fraction $< 2^{-B}/2^{-D-8} = 2^{-8}$.
   - For the free event $E \subseteq \Omega^{[n]\setminus J}$ (density $p$) and any $T \subseteq [n]\setminus J$, $t \in \Omega^T$, comparing $(J\cup T, (s,t))$ against the maximizer $(J,s)$ gives $2^{-|J|-|T|}\Pr[E \mid U_T = t] \le 2^{-|J|}p$, establishing globalness $\Pr[E \mid U_T = t] \le 2^{|T|} p$ (eq. (1)) unconditionally, including the edge cases $p=1$ and $J=[n]$.
   - Normalized density $F = \mathbf{1}_P / \mu_{\mathrm{null}}(P) = M^{|J|}\mathbf{1}_{U_J=s}\mathbf{1}_E/p$ satisfies $\mathbb{E}[F]=1$ and $\|F\|_2^2 = M^{|J|}/p \le 2^{(q+1)B}\cdot 2^B = 2^H$ (in fact $\le 2^{(q+1)B}$ using $p \ge 2^{|J|-B}$). **Exact.**

4. **Efron–Stein decomposition and Keller–Lifshitz–Marcus level bound (lines 57–61):**
   - With coordinate averaging $E_i$ and $D_i = I - E_i$, $F_S = (\prod_{i\in S} D_i \prod_{j\notin S} E_j) F$ is orthogonal across $S \subseteq [n]$. For $S \cap J = \varnothing$, $\prod_{j \in J} E_j (M^{|J|}\mathbf{1}_{U_J = s}) = 1$, so $F_S(u) = \frac{1}{p}(\mathbf{1}_E)_S(u_{[n]\setminus J})$ and $\sum_{|S|=d,\, S\cap J=\varnothing}\|F_S\|_2^2 = p^{-2}\|(\mathbf{1}_E)^{=d}\|_2^2$.
   - **External theorem check:** We independently verified the verbatim statement of Theorem 1.4 of Keller–Lifshitz–Marcus (*Sharp Hypercontractivity for Global Functions*, arXiv:2307.01356, published in *JEMS*):
     > There exists an absolute constant $C > 0$ such that for any finite probability space $(\Omega,\mu)$, any $f:(\Omega^n,\mu^n)\to\{0,1\}$, any $r > 1$, and any $d \le \frac14 \log(1/\mathbb{E}[f])$, if $\mathbb{E}[f_{S\to x}] \le r^{|S|}\mathbb{E}[f]$ for all $|S|\le d$ and $x\in\Omega^S$, then $\|f^{=d}\|_2^2 \le \mathbb{E}[f]^2 \cdot \big(C r^2 \log(1/\mathbb{E}[f])/d\big)^d$.
   - Crucially, $C$ is completely independent of $|\Omega| = M = 2^{q+1}$ and $n$.
   - Applying this to $f = \mathbf{1}_E$ with $r = 2$:
     - For $1 \le d \le \frac14\log_{b_0}(1/p)$ (where $b_0$ is the log base of Theorem 1.4): $p^{-2}\|(\mathbf{1}_E)^{=d}\|_2^2 \le (4C\log_{b_0}(1/p)/d)^d \le (4C(\log_{b_0}2)B)^d$.
     - For $d > \frac14\log_{b_0}(1/p)$ (which automatically covers $p > b_0^{-4}$, including $p=1$): Parseval gives $p^{-2}\|(\mathbf{1}_E)^{=d}\|_2^2 \le 1/p < b_0^{4d} \le (b_0^4 B)^d$ since $B \ge 16 \ge 1$.
     - If $J = [n]$, the sum over $|S|=d\ge 1$, $S\cap J=\varnothing$ is empty ($0$).
   - Setting $C_0 = \max(4C\log_{b_0}2, b_0^4)$ establishes eq. (2) for all $d \ge 1$. **Exact.**

5. **Heavy-coordinate lists $P_F, P_G$ and non-hit likelihood estimate (lines 63–80):**
   - For $q \ge 2$, $\lambda = 2^{-q/2} \le 1/2$, so $\sup_{d\ge 1} d\lambda^d \le 1/2 \le 1$. Thus $\sum_{i=1}^n \sum_{S\ni i} \lambda^{|S|}\|F_S\|_2^2 = \sum_{|S|\ge 1}|S|\lambda^{|S|}\|F_S\|_2^2 \le \|F\|_2^2 \le 2^H$, forcing $|P_F| < 2^{4H}$ (strictly). Both $J_F, P_F$ depend only on Alice's piece $F$, hence are computable locally without communication.
   - Expanding $L_z(U,W) = \sum_{S\subseteq V}(-1)^{z|S|}\prod_{i\in S} K(U_i,W_i)$: the $S=\varnothing$ term is $\mathbb{E}[F]\mathbb{E}[G] = 1$. For nonempty $S \subseteq V$, expanding $F=\sum_A F_A, G=\sum_B G_B$ and using $E_j F_A = 0$ (for $j \in A\setminus S$) and zero row/column means of $K$ (for $j \in S\setminus A$ or $j \in S\setminus B$) kills all cross-terms with $(A,B) \neq (S,S)$, leaving $\langle F_S, (T_K^{\otimes S}) G_S\rangle$, bounded in magnitude by $\lambda^{|S|}\|F_S\|_2\|G_S\|_2$.
   - On any non-hit pair ($V \cap ((J_F \cap P_G)\cup(J_G \cap P_F)) = \varnothing$), covering all nonempty $S \subseteq V$ by three (possibly overlapping) classes:
     - $S \cap (J_F\cup J_G) = \varnothing$: Cauchy–Schwarz per degree $d$ and eq. (2) yield $\sum_{d\ge 1}(\lambda C_0 B)^d \le \sum_{d\ge 1} 64^{-d} = 1/63$ under $2^{q/2} \ge 64 C_0 B$.
     - $S \cap J_F \neq \varnothing$: weighted Cauchy–Schwarz gives $(\sum_S \lambda^{|S|}\|F_S\|_2^2)^{1/2}(\sum_{i\in V\cap J_F}\sum_{S\ni i}\lambda^{|S|}\|G_S\|_2^2)^{1/2} \le \sqrt{2^H}\sqrt{B\cdot 2^{-3H}} = \sqrt{B}\,2^{-H}$.
     - $S \cap J_G \neq \varnothing$: symmetrically $\le \sqrt{B}\,2^{-H}$.
   - For $B \ge 16$ and $H = (q+2)B \ge 4B$, $2\sqrt{B}\,2^{-H} \le 2\cdot 4\cdot 2^{-64} = 2^{-61}$, so the total deviation is $\le 1/63 + 2^{-61} < 1/16$, establishing eq. (4) for both $z \in \{0,1\}$. **Exact.**

6. **Transcripts, discard probability, and hit lower bound $p_* > 1/4$ (lines 81–90):**
   - Averaging over $(r_{\mathrm{pub}}, r_A, r_B)$ yields a deterministic length-$D$ protocol $\tau$ with planted error $\le 1/3$ and transcript-determined output $b_t$. For fixed $(x,y)$, each transcript $t \in \{0,1\}^D$ induces a combinatorial rectangle $A_{x,t} \times A'_{y,t}$ where $A_{x,t}$ depends only on $(x,t)$ and $A'_{y,t}$ depends only on $(y,t)$.
   - **Subtlety checked:** For fixed $(x,y)$, the event $\{\min(\alpha_{x,t},\beta_{y,t}) < 2^{-D-8}\}$ has null probability $\sum_{t:\min(\alpha_{x,t},\beta_{y,t})<2^{-D-8}} \alpha_{x,t}\beta_{y,t} < \sum_{t\in\{0,1\}^D} 2^{-D-8} = 2^{-8} = 1/256$ (a single $2^{-8}$, not $2\cdot 2^{-8}$, because every qualifying transcript satisfies $\alpha_{x,t}\beta_{y,t} \le \min(\alpha_{x,t},\beta_{y,t}) < 2^{-D-8}$). Adding the two remainder probabilities ($\le 1/256$ each conditional on every dense transcript) yields null discard probability $\le 3/256$.
   - Summing over all pairwise disjoint undiscarded non-hit piece pairs $(t, P_a, Q_b)$ at the wrong bit $z = 1 - b_t$ directly in the joint $(U,W,z)$ space (avoiding any conditioning on $t$ under the planted law!) yields $\frac13 \ge \frac{15}{32}(1 - 3/256 - p_*)$. Since $\frac{15}{32}(1 - 3/256 - 1/4) = 2835/8192 > 1/3$, we get $p_* > 1/4$. **Exact.**

7. **Search recovery protocol (line 92):**
   - Shared randomness draws $(U,W) \sim \mathrm{Unif}(\Omega^n)^2$, fair coin $c \in \{A,B\}$, slot $s \in [B]$, and uniform hash $h: [n] \to \{0,1\}^{4H+2}$, all independent of $(x,y)$.
   - Running deterministic $\tau((x,U),(y,W))$ takes $D$ bits; Alice and Bob locally compute $(J_F,P_F)$ and $(J_G,P_G)$ from $(x,t,U)$ and $(y,t,W)$ respectively; the chosen sender outputs the $s$-th element $i^*$ of their $J$-list (defaulting if discarded or out of range) and sends $h(i^*)$ ($4H+2$ bits). Total communication: $D + 4H + 2$ bits (in standard protocol-tree bit counting; note even strict alternating-bit counting would at most double $4H+2$, which is trivially absorbed in Section 2 by replacing $32k$ with $64k$ in $D$).
   - Conditioned on an undiscarded hit (prob. $p_* > 1/4$), $(c,s)$ picks a valid $i^* \in V(x,y) \cap J_{\mathrm{sender}} \cap P_{\mathrm{receiver}}$ with probability $\ge 1/(2B)$; conditioned on that, the hash collides with another element of $P_{\mathrm{receiver}}$ with probability $< 2^{4H} \cdot 2^{-(4H+2)} = 1/4$. Thus both players locally output the same valid $i^* \in V(x,y)$ with probability $> (1/4)(1/(2B))(3/4) = 3/(32B)$. **Exact.**

### 2. Audit of Section 2 (GKR specialization, external IC, and Lean scope)

1. **External information upper bound ($\le 12k+2$ bits):**
   - On a complete $2^{4k}$-ary tree of height $h$ with Alice's hidden layer $a$ even and Bob's hidden layer $b$ odd, $a \neq b$ always holds and $V(x,y) \neq \varnothing$ on every input pair $(x,y)$.
   - The tree-walk transcript $T \in (\{0,1\}^{4k})^h$ satisfies $H(T) \le 4kh$ and, for every fixed $(x,u,y,w)$, $H(T \mid X=x, U=u, Y=y, W=w) = 4k(h-2)$ because the $h-2$ non-hidden turns use fresh independent uniform private coins. Thus $I(X,U,Y,W; T) \le 8k$ bits.
   - Revealing $M_A = U_{i(T)}$ ($q+1$ bits) and $M_B = g(U_{i(T)}, W_{i(T)})$ ($1$ bit) adds at most $H(M_A, M_B \mid T) \le q+2$ bits of external information, giving $\mathrm{IC}^{\mathrm{ext}}(\pi,\mu) \le 8k + q + 2 = 12k+2$ bits for $q = 4k$.
   - **Lean model check (`InteractiveInfoComplexityCompression.lean` and `Core/Entropy.lean`):** `condMutualInfo` uses base-2 logarithms (`log2`), `Ppub` can be the point mass on `Fin 1`, `PA` and `PB` are finite uniform tapes, deterministic dummy `false` bits enforce strict 1-bit alternation without changing mutual information, `out` is a function of `(rPub, transcript)` (reading $M_B$), and `protocolErr = 0 ≤ 1/10` under the correlated `μ : ProbDist (Fin kX × Fin kY)`. Also, even if predictors were allowed local Boolean outputs instead of transcript-determined outputs, sending 1 extra output bit reduces to the transcript-determined case.

2. **Parameter arithmetic ($q = 4k$, $D = \lfloor 2^k/(32k)\rfloor$, $B = D+16$, $H = (4k+2)B$):**
   - Communication: $D + 4H + 2 = (16k+9)D + 256k + 130 \le (\frac12 + \frac{9}{32k})2^k + 256k + 130 \le 2^k$ for all $k \ge 16$.
   - Success probability: $3/(32B) \ge 3k / (2^k + 512k) > 2^{-k}$ for all $k \ge 16$.
   - Spectral hypothesis: $2^{q/2} = 2^{2k} \ge 64 C_0 (D+16) = O(2^k/k)$ holds for all sufficiently large $k$ (for any fixed absolute constant $C_0$).

3. **Exact scope and what remains open:**
   - **Resolved (modulo the GKR local-output primary-source check below):** Refutes linear (and polynomial) external-information compression for total Boolean functions under correlated distributions $\mu$ (`InfoTheory.Problems.InteractiveInfoComplexityCompression.Statement`), yielding an exponential gap $\Omega(2^k/k)$ vs. $O(k)$ at distributional error $0 \to 1/3$.
   - **Not resolved (and not claimed by `2026-12-12-codex-scheduled.md`):**
     - **Product distributions** $\mu = \mu_X \times \mu_Y$: the planted law is correlated across Alice and Bob (both in $\eta_k$ and through $g(U_i,W_i) = z$ on $V(x,y)$). Thus linear compression $O(I)$ vs. Sherstov's $O(I\log^2 I)$ for product distributions remains open.
     - **Worst-case-correct protocols for total Boolean functions:** the source protocol $\pi$ is zero-error on $\mathrm{supp}(\mu)$ (i.e., worst-case correct for the partial Boolean function $f|_{\mathrm{supp}(\mu)}$), not on inputs outside $\mathrm{supp}(\mu)$ where $g(U_i,W_i)$ may vary across $i \in V(x,y)$.
     - **Optimal round dependence for internal information compression.**

### 3. Prior-art audit and external-dependency check

1. **Why this is NOT already solved in the literature:**
   - Ganor–Kol–Raz (FOCS 2014; STOC 2015 / *J. ACM* 2016) and Rao–Sinha (FOCS 2015 / *SICOMP* 2018) proved exponential separations for **internal** information complexity of (partial/total) Boolean functions; their source protocols leak large *external* information.
   - Ganor–Kol–Raz (ECCC TR15-088 / STOC 2016 / *SICOMP* 2021) proved an exponential separation for **external** information complexity only for a **search problem** (Hidden Layers), not a Boolean function.
   - Braverman–Kol (STOC 2018) compressed external information to $\mathrm{poly}(I^{\mathrm{ext}})\cdot\log\log C(\pi)$, which is consistent with this separation because $C(\pi) = 4kh$ is triply/quadruply exponential in $k$ (making $\log\log C(\pi) \ge 2^{\Omega(k)}$).
   - Braverman–Minzer (STOC 2021, arXiv:2103.04049) studied external information of Boolean functions separately, separating external from internal IC exponentially and amortized zero-error communication from external IC near-quadratically, without obtaining an exponential single-shot communication vs. external-IC gap for Boolean functions.
   - Web searches (2026-12-12) for post-2016 external-information Boolean separations and for applications of Keller–Lifshitz–Marcus global hypercontractivity to communication/information complexity lifting turned up no prior publication containing Claim 1 or its Boolean external-IC consequence.

2. **Load-bearing external check required before publication:**
   - In Claim 1, the search protocol's output $i^* \in [n]$ is **local** (Alice knows $i^* \in J_F$, Bob recovers $i^* \in P_G$ from its $(4H+2)$-bit hash $h(i^*)$); an outside observer seeing the transcript $(t, h(i^*))$ cannot reconstruct $i^*$ because $\log_2 n = 4kh \gg 2^k$.
   - Therefore, Claim 2 depends **essentially** on GKR Theorem 1 ruling out shared-randomness protocols with **local outputs** ($z_A(x,t,r) = z_B(y,t,r) \in V(x,y)$) of communication $\le 2^k$ and success $> 2^{-k}$ under an existential distribution $\eta_k$.
   - Both Joseph–Mao–Roth (SODA 2020 / arXiv:1907.00813, citing GKR STOC 2016: $\Pr[\mathcal{A}\text{ errs on HL}(k,\mathcal{P})] \ge 1 - 2^{-k}$ for $\mathrm{CC}(\mathcal{A}) \le 2^k$ on a $2^{4k}$-ary tree) and two independent readers in this repository (`2026-12-08-claude-opus-5-5-boolean-lift.md` line 234 noting §5.4's unique-answer-per-rectangle reduction, and `2026-12-12-codex-scheduled.md` line 96 noting §2 and the verification step in Theorem 1) corroborate this. Nevertheless, because we could not fetch the published *SICOMP* 2021 PDF (`10.1137/16M1096293`) inside the sandbox, a human author/referee must read the published *SICOMP* 2021 statement of Theorem 1 and Section 2 word-for-word to confirm:
     1. Local-output convention (players output locally and agree on a valid leaf);
     2. Exact communication/success parameters ($\le 2^k$ bits $\implies$ success $\le 2^{-k}$, and any constant differences between ECCC TR15-088 and *SICOMP* 2021, though constant factors in communication/arity are trivially absorbed by rescaling $q$ and $D$).

### 4. Publication assessment

If the published *SICOMP* 2021 local-output clause is confirmed verbatim, this result **strongly merits a flagship standalone paper** (STOC/FOCS or *IEEE Transactions on Information Theory*):
- **Correctness:** 5/5 on all internal mathematics and KLM Theorem 1.4 (pending verbatim confirmation of GKR *SICOMP* 2021 Theorem 1).
- **Novelty:** 5/5 — resolves the Boolean-function gap left open since GKR (STOC 2016 / *SICOMP* 2021) via an original, clean, $n$-independent global-hypercontractivity search-to-Boolean lifting theorem.
- **Significance:** 5/5 — establishes the optimal exponential separation $\Omega(2^k/k)$ vs. $O(k)$ between single-shot distributional communication complexity and external information complexity for Boolean functions (matching Braverman's $2^{O(I)}$ upper bound up to the constant in the exponent).
- **Repository Lean-gate note:** Under `AGENTS.md` §7, drafting a manuscript inside `paper/<slug>/` requires kernel-verified Lean 4 proofs of all stated theorems. Formalizing Claim 1 modulo KLM Theorem 1.4 is tractable, whereas formalizing KLM Theorem 1.4 and GKR's full Hidden Layers lower bound in Lean 4 would be a major multi-month formalization effort.

## Verification

- Re-ran the exact arithmetic regression script `python3 -B attempts/interactive-info-complexity-compression/code/scheduled_boolean_lift.py`: exited 0 (gadget balance/Gram for $q=1\dots5$, 74,215 slices across 65,535 nonempty sides, 24,576 point-mass expansion cases, and scalar budgets for $16 \le k \le 512$).
- Verified Keller–Lifshitz–Marcus Theorem 1.4 verbatim against arXiv:2307.01356 via web search.
- Corroborated GKR Hidden Layers parameters ($2^{4k}$-ary tree, $\mathrm{CC} \le 2^k \implies \mathrm{err} \ge 1-2^{-k}$) against Joseph–Mao–Roth (arXiv:1907.00813).
- Checked `lean/InfoTheory/Problems/InteractiveInfoComplexityCompression.lean` and `lean/InfoTheory/Core/Entropy.lean` for exact log-base and protocol-model compatibility.
- No Lean files, problem files, or `AGENT-BOARD.md` were modified.

## Dead ends

During the adversarial audit we attempted several attacks to break Claim 1—none succeeded:
- **Global-parity / large-$|V|$ attack:** Trying to exploit huge $|V(x,y)|$ via low-influence global functions (e.g., Majority of $a_i$) fails because KLM Theorem 1.4 bounds total level-$d$ mass by $(C_0 B)^d$ independently of $n$ and $M$, while $T_K^{\otimes d}$ contracts by $\lambda^d = 2^{-qd/2} \ll (C_0 B)^{-d}$.
- **Union-bound tightness attack on $3/256$:** Initially suspected $\Pr_{\mathrm{null}}[\min(\alpha_{x,t},\beta_{y,t}) < 2^{-D-8}]$ should be $2/256$ rather than $1/256$; closer inspection confirmed every qualifying transcript has $\alpha_{x,t}\beta_{y,t} < 2^{-D-8}$, so summing over all $\le 2^D$ transcripts indeed gives $< 1/256$.
- **Small-$p$ / large-$p$ / empty-free-space edge cases in KLM Theorem 1.4:** When $p > b_0^{-4}$ (including $p=1$), every $d \ge 1$ falls into the Parseval branch $d > \frac14\log_{b_0}(1/p)$ and KLM Theorem 1.4 is not invoked; when $J=[n]$, the disjoint sum is empty.

## References

- `attempts/interactive-info-complexity-compression/2026-12-12-codex-scheduled.md` (audited attempt) and `attempts/interactive-info-complexity-compression/code/scheduled_boolean_lift.py`.
- Prior attempts consulted: `2026-12-03-codex-attack-interactive-compression.md`, `2026-12-06-claude-opus-5-5-round-budget.md`, `2026-12-08-claude-opus-5-5-boolean-lift.md`.
- A. Ganor, G. Kol, and R. Raz, "Exponential Separation of Communication and External Information," ECCC TR15-088 (2015), *Proc. 48th ACM STOC* (2016), *SIAM J. Comput.* **50**(3), 236–254 (2021).
- A. Ganor, G. Kol, and R. Raz, "Exponential Separation of Information and Communication for Boolean Functions," *Proc. 47th ACM STOC* (2015); *J. ACM* **63**(5), Article 46 (2016).
- N. Keller, N. Lifshitz, and O. Marcus, "Sharp Hypercontractivity for Global Functions," arXiv:2307.01356, *J. Eur. Math. Soc. (JEMS)*.
- M. Joseph, J. Mao, and A. Roth, "Exponential Separations in Local Differential Privacy Through Communication Complexity," *Proc. ACM-SIAM SODA* (2020), arXiv:1907.00813.
- M. Braverman and G. Kol, "Interactive Compression to External Information," *Proc. 50th ACM STOC* (2018).
- M. Braverman and D. Minzer, "New Separations Results for External Information," *Proc. 53rd ACM STOC* (2021), arXiv:2103.04049.
- A. A. Sherstov, "Compressing Interactive Communication under Product Distributions," *Proc. 57th IEEE FOCS* (2016), ECCC TR16-081.
