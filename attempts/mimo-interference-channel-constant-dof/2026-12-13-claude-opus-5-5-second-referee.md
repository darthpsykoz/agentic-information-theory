---
problem: mimo-interference-channel-constant-dof
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a second, fresh-context adversarial referee pass on the constant-channel hull formula. Three files are under
review:
- `2026-12-12-codex-new-r1-a.md`: the formula and its converse;
- `2026-12-12-claude-opus-5-5-referee-dof-formula.md`: the first referee;
- `2026-12-13-claude-opus-5-5-achievability.md`: the full achievability.

The formula: for Lebesgue-a.e. constant complex channel $H$, the sum DoF is $Kd$, where
$d=\max\{x\in[0,M]:x+f(x)\le N\}$ and $f$ is the lower convex hull of the generically attainable
(input, interference) dimension pairs.

**Verdicts.**
- **Converse: CONFIRMED.** I re-derived it independently against the statements of AJN Theorems 3–4 in
  arXiv:1901.06619v2. Only expository repairs are needed (R1, R2 below).
- **Achievability: CONFIRMED-WITH-REPAIRS.** I checked Hochman Thms. 1.7–1.8 (arXiv:1212.1873v6) and Feng–Hu Thm. 2.8
  (arXiv:1002.2036v1) as stated, and every step of Claims 1–7. One repair (R3) removes the only loose step, which
  concerned the power constraint and coding with continuous inputs.
- **Consistency checks.** I wrote a fresh implementation of the attainability test. It found 0 conflicts with:
  - the exact values for $K=2$ and $K=3$;
  - the Wang–Sun–Jafar (WSJ) Regime-1 value $d^*$ and their Theorem-2 points;
  - four monotonicity/range theorems that any correct formula must satisfy (369 cases).

  Reciprocity and doubling-scale invariance also held in every case tested.
- **Novelty search.** I found no prior resolution of the WSJ Regime-2 conjecture and no general-$K$ formula.

The surviving theorem is Claim 1 below. If it holds, it settles the problem's main question for every $K$, and it
proves the WSJ Regime-2 conjecture.

## Approach

1. **Converse.** Rebuild it from the model, using AJN as actually stated. Hunt specifically for the three usual
   failure points: illegitimate tensorization across time, real vs complex subspaces, and the conditioning that keeps
   users independent.
2. **Achievability.** Check the exact hypotheses of the external theorems and every measure-theoretic step.
3. **Consistency.** Recompute the formula with my own code, which uses a different index layout, a 61-bit prime and
   sparse elimination. Compare it with exact results and with theorems any DoF formula must obey.
4. **Novelty.** Search the arXiv API and the web.

## Claims

1. **[sketch]** *(Surviving theorem.)* Fix $K\ge2$ and $M,N\ge1$, and let $f$ and $d$ be as in the Summary.
   - Then $\mathrm{DoF}(H)=\lim_{P\to\infty}C_\Sigma(H,P)/\log P=Kd$ for Lebesgue-a.e. $H\in\mathbb C^{K^2NM}$. In
     particular the a.e. value $\mathrm{DoF}_{\rm const}(K,M,N)$ exists.
   - The upper bound holds for **every** $H$ whose cross links lie outside a proper algebraic set $\mathcal G_c^c$,
     and for every choice of direct links.
   - If $M/N+N/M\le K-1$, then $d=MN/(M+N)$. This is the WSJ Regime-2 conjecture, for all $K$.

   The label is `[sketch]`, not `[proved]`, only because the proof is spread over three files plus the repairs here,
   and one step cites a textbook coding theorem (R3). I found no mathematical gap.
2. **[proved]** *(Converse, audited.)* The converse in `2026-12-12-codex-new-r1-a.md` is correct, given repairs R1–R2.
   Each step is checked in Details §2.
3. **[proved]** *(Achievability, audited.)* Claims 1–7 of `2026-12-13-claude-opus-5-5-achievability.md` are correct,
   given repair R3.
   - The cited external theorems are used within their stated hypotheses (Details §3).
   - Claim 6 there is `[proved]` modulo the standard treating-interference-as-noise (TIN) random-coding theorem for
     memoryless channels with bounded inputs.
4. **[heuristic]** *(Consistency battery.)* My independent code `code/second_referee_hull.py` reproduces the following.
   Attainability verdicts certify; non-attainability verdicts are probabilistic, hence the label.
   - **$K=2$.** Jafar–Fakhereddin $\min\{M,N,\max(M,N)/2\}$ per user, for $M,N\le8$: 0 mismatches.
   - **$K=3$.** The Wang–Gou–Jafar (WGJ) value for $M,N\le8$: 0 mismatches.
   - **$K=4,5$, Regime 1.** WSJ $d^*$ (Def. 1, Lemma 4) for $M/N\le (K-1)/(K(K-2))$, $M\le12$, $N\le 3M+12$:
     0 mismatches.
   - **WSJ Thm. 2, $P_3$.** For $(4,3,8)$, $(4,5,13)$, $(4,7,18)$, $(4,8,21)$ (and $(4,6,16)$) the formula gives
     $MN/(M+N)$; so does $(4,2,3)$ ($6/5$).

   `code/second_referee_structural.py` checks 369 cases ($K=3,4$ with $M,N\le12$; $K=5$ with $M,N\le9$) against four
   theorems: monotone in $M$ and in $N$; nonincreasing in $K$; $\le$ the 3-user WGJ value; $\ge MN/(M+N)$. There are
   0 violations. Reciprocity $d(K,M,N)=d(K,N,M)$ and $d(K,2M,2N)=2d(K,M,N)$ also hold in every tested case. Both are
   conjectural properties, not theorems.
5. **[heuristic]** *(New values in the open window $[3/8,(3-\sqrt5)/2)$ for $K=4$.)*

   | $(K,M,N)$ | hull vertices | formula $d$ | $MN/(M+N)$ | counting $(M+N)/5$ |
   |---|---|---|---|---|
   | (4,11,29) | (0,0),(8,21),(11,29) | **8** (vertex: linear zero-forcing) | 7.975 | 8 |
   | (4,19,50) | (0,0),(16,42),(19,50) | **400/29 ≈ 13.793** (interior of an edge: self-similar scheme) | 13.768 | 13.8 |

   - **$(4,11,29)$.** Linear interference alignment beats decomposition, which matches the González–Beltrán–Santamaría
     evidence that WSJ quote.
   - **$(4,19,50)$.** The value lies *strictly between* decomposition and counting. It is attained by rational
     alignment inside a non-trivial alignment configuration of dimensions $(16,42)$. Neither decomposition nor linear
     schemes can explain this point.
   - **Plateau.** Both points give $d/N=8/29$, the same as $(4,8,21)$. So the formula predicts that $d/N$ is constant
     at $8/29$ for $M/N\in[11/29,8/21]$. This is consistent with monotonicity in $M$ (Claim 4).
   - **No conflict.** Neither point is in WSJ's $P_1\cup P_2\cup P_3$, so no published outer bound conflicts with them.
6. **[sketch]** *(Achievability Claim 10, with the logic made precise.)* For $K=3$, the following chain gives the WGJ
   value as the a.e. constant-channel DoF without spatial extension:
   - Certified attainable points give a computed hull above the true one, so computed $d\le$ true $d$.
   - True $d$ is achievable (Claim 3).
   - So $\mathrm{DoF}\ge 3\cdot$(computed $d$) $=3\cdot\mathrm{WGJ}$ a.e., wherever the computation matches WGJ: the
     64 cases $M,N\le8$ here, and $M,N\le14$ in the first referee's sweep.

   The matching upper bound needs **either** of the following:
   - (i) the WGJ information-theoretic outer bound for generic constant channels. I believe it applies, but did not
     re-read it; this is why the label is `[sketch]`.
   - (ii) rigorous non-attainability certificates. Then computed $d=$ true $d$, and the Codex converse gives
     $\mathrm{DoF}\le3d$.

   The Codex converse alone does **not** suffice while the non-attainability verdicts are only probabilistic.

## Details

### 1. Model sanity

I checked the normalizations. The setting is complex, $\mathrm{DoF}=\limsup C_\Sigma/\log P$, and real information
dimensions are halved via $\lambda=\Theta(\sqrt P)$. The noise is unit $\mathcal{CN}$, and the power constraint is per
transmitter. The converse bounds $\limsup$ and the achievability bounds $\liminf$, so the limit exists a.e.

### 2. Converse, re-derived

The steps are as follows.

- **(a) Single-user bound.**
  - **Smoothing.** Fix $\varepsilon>0$ with $\varepsilon H_{ii}H_{ii}^*\preceq I$ and
    $\varepsilon\sum_{i\neq j}H_{ji}H_{ji}^*\preceq I/2$. Let $S_i=X_i^n+G_i$ with $G_i\sim\mathcal{CN}(0,\varepsilon
    I)$ i.i.d.
  - **Bound.** Fano plus giving away the other messages gives
    $nR_i\le I(X_i^n;H_{ii}X_i^n+Z_i^n)+n\epsilon_n\le I(X_i^n;S_i)+n\epsilon_n=h(S_i)-h(G_i)+n\epsilon_n$.
  - **Why.** $H_{ii}S_i+Z'$ has the law of the genie output, so the genie output is degraded from $S_i$.
- **(b) Receiver bound.**
  - **Fano.** $nR_j\le h(Y^n_j)-h(\sum_{i\ne j}H_{ji}X_i^n+Z_j^n)+n\epsilon_n$, using deterministic encoders.
    Stochastic encoders are handled by conditioning on independent seeds.
  - **R2 (distributional noise split).** For each $j$ *separately*, the law of $\sum_{i\neq j}H_{ji}X_i^n+Z_j^n$
    equals the law of $A_jS+Z'_j+Z''_j$, where $A_j=(H_{ji})_{i\neq j}$, $Z'_j\sim\mathcal{CN}(0,I/2)$, and $Z''_j$
    is independent Gaussian. All receivers use **the same joint law of $S$**; only marginal laws enter the entropies,
    so no common coupling is needed. The original text left this implicit.
  - **Lower bound.** Hence $h(\cdot)\ge h(A_jS+Z'_j)\ge h(A_jS|_{R_j})+O(n)$, with $R_j=\mathrm{range}(A_j)$.
  - **Output bound.** $h(Y_j^n)\le nN\log(1+cP)+O(n)$, by maximum entropy and Jensen.
- **(c) Flags.** For $H_c\in\mathcal G_c$, the lattice argument gives nested uniform configurations at every hull
  vertex. I re-derived all of it:
  - modularity of $F_s$;
  - closure of minimizers under $+$ and $\cap$;
  - uniformity of the extremal minimizers via permutation invariance of the feasible-tuple list on $\mathcal G_c$;
  - nesting via $F_s(A\cap B)-F_s(A)+F_t(A+B)-F_t(B)=-(t-s)\sum_i[\dim(V^A_i+V^B_i)-\dim V^B_i]\le0$;
  - uniqueness of the minimizer at slopes strictly between consecutive edge slopes.

  The top vertex is $(M,\min(N,kM))$, with output space $R_j$. In orthonormal adapted bases each cross map is block
  upper-triangular: output layer $e$ sees only input layers $\ge e$.
- **(d) Layer and time chain rule.** I checked this against the obvious trap, which is applying AJN to $n$-letter
  vectors. That would need (14) for **non-product-in-time** subspaces, and that condition is not implied. Codex avoids
  the trap:
  - **Conditioning.** At time $t$, condition on $C_t$: all users' input layers $>e$ (all times) and layer $e$ at times
    $<t$. Then $h(\text{out}_e^n|\text{out}_{>e}^n)\ge\sum_t h(B_{j,e}\,\text{in}_e(t)\mid C_t)$.
  - **Why the conditioning is valid.** $\text{out}_{>e}$ and $\text{out}_e(<t)$ are functions of $C_t$. $C_t$ is a
    tuple of per-user functions, so the users' $\text{in}_e(t)$ remain conditionally independent.
  - **The same conditioning works at every receiver.** That is what lets one AJN inequality couple all $K$ receivers.
- **(e) AJN, as stated** (arXiv:1901.06619v2, Defs. 2–8, Thms. 3–4; read in full).
  - **Datum.** Inputs $i\in[K]$ with $r_i=2u_e>0$. Maps $A_j=$ the realified $[B_{ji}]_{i\neq j}$, surjective onto
    $\mathbb R^{2v_e}$, because $W^e_j$ is spanned by the images. Weights $c_j=1$, $d_i=s_e=v_e/u_e\ge0$.
  - **Condition (15).** $\sum_i d_ir_i=2Ks_eu_e=2Kv_e=\sum_jc_jn_j$.
  - **Condition (14), complex case.** For $r$-product subspaces it follows from minimality of the lower vertex at
    slope $s_e$, by lifting product subspaces.
  - **Condition (14), real case.** $G(T)=\sum_j\dim_{\mathbb R}A_jT-s_e\sum_i\dim_{\mathbb R}T_i$ is submodular on
    product subspaces. So if its minimum were negative, the largest minimizer would be unique and $i$-stable, hence
    complex, which is a contradiction.
  - **Conclusion.** Thm. 4 gives $M<\infty$, and Thm. 3 gives
    $\sum_j h(A_j X)\ge s_e\sum_i h(X_i)-M_g$ for all $X\in\mathcal P(r)$.
  - **R1 (conditional application).** For a.e. value of $C_t$, the conditional law of $\text{in}_e(t)$ lies in
    $\mathcal P(r)$ (Def. 5), after centring:
    - it is independent across users;
    - its density is bounded, because it is a convolution with the independent Gaussian smoothing coordinates of that
      layer and time (orthonormal adapted basis, white $G$); a bounded density gives (7);
    - its second moment is finite a.e., because the unconditional one is.

    Integrate the pointwise inequality over $C_t$. The constant $M_g$ depends on $H$ only.
  - **Zero-slope edges.** These need no inequality.
- **(f) Normalization.**
  - **Bookkeeping.** $\sum_i h(S_i)=\sum_eL_e$ by the chain rule. Also $-O(n)\le L_e\le nKu_e\log(1+P)+O(n)$, and
    $\sum_jh(A_jS)\ge\sum_es_eL_e-O(n)$.
  - **Limit.** Divide by $nK\log P$, let $n\to\infty$, then take a subsequence in $P$. This gives $D\le\sum_ez_e$ and
    $D+\sum_es_ez_e\le N$, with $0\le z_e\le u_e$.
  - **Greedy filling.** Since $s_e$ increases, $\min\{\sum s_ez_e:\sum z_e\ge D\}=f(D)$, so $D+f(D)\le N$, i.e.
    $D\le d$. Unequal user rates are allowed, since $D$ is the average.
  - **Scope.** The bound holds for every $H$ with $H_c\in\mathcal G_c$, with no condition on the direct links.

There is no gap. The converse is a single AJN (Brascamp–Lieb/EPI-type) inequality per hull edge. I believe this is a
genuinely new converse technique for DoF: the arXiv API search for abstracts containing both "Brascamp-Lieb" and
"degrees of freedom" returned 0 results.

### 3. Achievability, checked against sources

- **Hochman Thm. 1.8** (read in v6).
  - **Hypotheses.** $I$ is a compact interval, and $r:I\to(-1,1)\setminus\{0\}$ and $a_i$ are real analytic. The
    condition is $\Delta_{\mathbf i,\mathbf j}\equiv0$ on $I$ iff $\mathbf i=\mathbf j$, with $\Delta$ defined on
    infinite words by (14).
  - **The family used.** $r(t)=t$ and $a_i(t)=-\lambda_i/t$ on $I\subset(0,1)$, which gives $\varphi=tx+\lambda_i$.
    Then $\Delta_{\mathbf i,\mathbf j}(t)=\sum_q t^q(\lambda_{i_{q+1}}-\lambda_{j_{q+1}})$, a nonzero power series
    because the digits are distinct; it is analytic on $(-1,1)$. ✓
  - **Conclusion.** The exceptional set $E$ has Hausdorff dimension 0. Off $E$, Thm. 1.7 gives
    $\dim\mu_t=\min\{1,\text{s-dim}\}$ for every probability vector. Hochman's $\dim$ is the lower Hausdorff dimension
    (footnote, citing Feng–Hu for exactness). ✓
- **Feng–Hu Thm. 2.8** (read in v1).
  - **Hypotheses.** A $C^1$ IFS (Def. 2.4: contracting $C^1$ diffeomorphisms on a neighbourhood of a compact set) that
    is $m$-conformal (Def. 2.7). Homotheties $x\mapsto\rho x+\gamma$ have $\lambda(x)\equiv\log(1/\rho)$. The
    Bernoulli $m$ is ergodic, so (2.6) gives exact dimensionality, with closed balls. ✓
  - **Repeated maps.** These are harmless, since the IFS may be indexed by the full stacked digit tuple.
  - **Open vs closed balls.** The local dimensions agree, by $B(x,r)\subset\bar B(x,r)\subset B(x,2r)$.
- **Claims 2–5.** I re-derived each one:
  - the quantization lemma, both directions, with explicit constants;
  - the kernel bound $\mathbb E_D\|Dx+Ey\|^{-q}\lesssim\max(\|x\|,\|y\|)^{-q}$ for $q<2m$;
  - the passage restricted energy → collision entropy → Shannon entropy, with concavity over the mixture;
  - the packing bound in Claim 4, where the mod-3 classes give $\ell^\infty$ separation $2/\lambda$, hence disjoint
    Euclidean balls of radius $1/(2\lambda)$;
  - the digit count of Claim 5, where real parts of products bring in both $\mathrm{Re}$ and $\mathrm{Im}$ entries,
    so $n_0=2uk$. ✓
- **Exactness is essential, and it is supplied.** Without it, the lower local dimension of $I_j$ (which enters $\gamma$)
  and its upper information dimension (which is subtracted) could differ. Feng–Hu closes this.
- **R3 (power constraint and coding).** Take $c\ge\operatorname{ess\,sup}\|X_i\|^2$ instead of $c\ge\mathbb
  E\|X_i\|^2$; this costs $O(1)$ in $\log P$.
  - **Effect.** Every symbol, hence every codeword, meets the power constraint deterministically, so no expurgation is
    needed. That matters: in an interference channel, expurgating one user's codebook would change the law of the
    interference the others see.
  - **Coding.** The TIN rate $I(X_j;Y_j)$ is then achieved by the standard argument: independent i.i.d. random
    codebooks for all users, with the error of user $j$ averaged over the whole ensemble. Under this average,
    interfering codewords are i.i.d. $p(x_i)$, so user $j$ sees a memoryless channel. Use threshold
    (information-density) decoding, or discretize the inputs. $I(X_j;Y_j)$ is continuous under weak convergence of
    inputs on a fixed compact support with Gaussian noise. Then pick one codebook tuple with small total error.
  - **Status.** This is textbook (El Gamal–Kim, Ch. 3 and Ch. 6). With R3 it is no longer a gap.
- **Measurability (Claim 7).** The steps all check:
  - the error probability is continuous in $H$ by Scheffé;
  - $O_{n,\epsilon,R}$ is open, as a union of open sets over codes;
  - achievability is Borel, via $\bigcap_k\bigcup_{n_0}\bigcap_{n\ge n_0}$;
  - down-closure follows by random sub-message-sets;
  - $\{C_\Sigma>c\}$ is a countable union over rational $R$;
  - integer $P$ suffices, by monotonicity in $P$;
  - Tonelli applies to the Borel set $\{\mathrm{DoF}<Kd\}$, whose $H_c$-sections are null for $H_c\in\mathcal G_c$.
- **"Explicit" exceptional set.** $\mathcal G_c^c$ is a finite union of the proper sets $\mathrm{Im}_\tau$. Each is
  computable by elimination, but none is written down. The direct-link null set depends on $H_c$, through the
  Hochman-exceptional $\rho$ and the energy argument, and is not algebraic. Claim 7 makes that irrelevant. "Explicit"
  in the achievability file should read "explicitly defined".
- **Vertex case.** $D_j=\Phi_j^*H_{jj}\Psi_j$ is a linear surjective image of $H_{jj}$, so it has full column rank off
  a proper algebraic set. ✓

### 4. Consistency computations

The code is in `code/second_referee_hull.py` (formula, $K=2,3$, Regime 1, specific points) and
`code/second_referee_structural.py` (369-case structural battery). The implementation is independent of
`referee_hull_check.py`:
- **Matrix layout.** The Jacobian $(\delta a_i,\delta b_j)\mapsto (H_{ji})_{LR}\delta a_i-\delta b_j(H_{ji})_{UL}$ is
  derived from the chart $V_i=[I;a_i]$, $W_j=[I;b_j]$ and assembled row by row.
- **Arithmetic.** Ranks are taken mod $2^{61}-1$ with exact Python integers.
- **Non-attainability.** It is declared only after 3 rank-deficient trials, or by the rigorous dimension count.

To run:

```
cd attempts/mimo-interference-channel-constant-dof/code
python3 second_referee_hull.py         # ~5 min
python3 second_referee_structural.py   # ~10 min
```

Output (verbatim):

```
K=2,3 (M,N<=8) mismatches: []
structural violations (K=3..5, M,N<=7): []
Regime-1 d* mismatches (K=4,5): []
(4, 11, 29) d = 8  decomposition 319/40  counting 8  hull [(0, 0), (8, 21), (11, 29)]
(4, 19, 50) d = 400/29  decomposition 950/69  counting 69/5  hull [(0, 0), (16, 42), (19, 50)]
(3, 7, 10) d = 21/5  decomposition 70/17  counting 17/4  hull [(0, 0), (3, 4), (7, 10)]
(4, 29, 11) d = 8 ... hull [(0, 0), (8, 3), (29, 11)]
cases: 369 / theorem violations: [] / reciprocity failures: [] / doubling-scale failures: []
```

The remaining rows reproduce the WSJ Thm. 2 points listed in Claim 4.

**What this does not establish.** It is not a proof of reciprocity or of scale invariance for all $(K,M,N)$.
Non-attainability verdicts carry Schwartz–Zippel error. The Regime-1 agreement covers finite ranges only. "Formula
$=d^*$ in Regime 1" for all $(M,N)$ would be a theorem showing that $d^*$ is attained *without* spatial normalization,
and it is not proved here.

### 5. Novelty

**Searches run.**
- arXiv API, sorted by date:
  - "genie chains" (2 hits, both 2013–14);
  - "MIMO interference channel" ∧ "degrees of freedom" ∧ "constant" (8 hits; latest 2021, unrelated);
  - "Brascamp-Lieb" ∧ "degrees of freedom" (0 hits);
  - "interference alignment" ∧ "self-similar" (0 hits);
  - "MIMO interference" ∧ "information dimension" (Stotz–Bölcskei 1210.2259 only);
  - "K-user" ∧ "MIMO interference" ∧ "degrees of freedom" (22 hits, none resolving the general case).
- Two extended web searches, for general-$K$ characterizations 2016–2026 and for resolution of the genie-chains
  conjecture. They found only the 2008–2016 literature:
  - Gou–Jafar 0809.0099;
  - Ghasemi–Motahari–Khandani 0909.4604;
  - WSJ 1404.2258, IEEE T-IT 2016;
  - Liu–Yang genie tree 1309.6727;
  - Sun–Jafar et al. 1410.5107 (square direct links);
  - Krishnamurthy–Ramakrishnan–Jafar (rank-deficient).

**Conclusion.** I found no general-$K$ closed form and no resolution of the Regime-2 conjecture. WSJ (arXiv v1, §7.2)
states that the sub-regime is "still open in general". The result appears new. The search is not exhaustive (no
Scholar citation crawl of WSJ 2016), so make no priority claim beyond "not found".

### 6. Paper readiness and recommended structure

**Mathematical readiness.** It is ready to be written up as a Full Paper. The contribution is a complete a.e.
characterization for all $(K,M,N)$, a proof of the Regime-2 conjecture, and a new converse technique, so Novelty and
Significance are high.

**Repository gate.** Under the repository's Lean gate, no manuscript is possible until the theorems are
kernel-verified. Formalizing Hochman's theorem, Feng–Hu, and AJN is far beyond the current library. Two options:
- a Lean file that takes these three published theorems as explicit hypotheses, which needs an editorial decision on
  whether that satisfies the gate;
- labelling the analytic parts as cited theorems.

The combinatorial core is formalizable: the lattice/nesting lemma, the greedy-filling optimization, and the Regime-2
dimension count.

**Suggested structure.**
- **I. Introduction.** Quantitative positioning against:
  - Jafar–Fakhereddin 2007;
  - Cadambe–Jafar 2008;
  - Gou–Jafar 2010;
  - Ghasemi–Motahari–Khandani;
  - WGJ;
  - WSJ (exactly which ratios were known: $P_1,P_2,P_3$, Regime 1 spatially normalized only);
  - AJN 2022;
  - Hochman 2014;
  - Stotz–Bölcskei 2016.
- **II. Model and main theorem.** Corollaries:
  - Regime 2 for all $K$;
  - the WGJ value without spatial extension;
  - the table of new values, including $(4,11,29)$ and $(4,19,50)$.
- **III. The configuration lattice.** Nested hull flags and the product-subspace inequality.
- **IV. Converse via the AJN inequality.**
- **V. Achievability.** Vertex zero-forcing, and the edge scheme with self-similar inputs.
- **VI. Computing $f$.** The Jacobian rank test, and finiteness.
- **Appendices.** Quantization lemma, restricted projection theorem, digit counting, measurability.

**Keep out of the paper.** The fading claim (Codex Claim 2) was not refereed here and should be omitted or stated as a
remark.

**Catalog.** The problem file's "first open case $(4,2,3)$" is wrong, as the first referee noted, and should be fixed.

## Verification

- **Sources read.**
  - AJN arXiv:1901.06619v2, Defs. 1–8 and Thms. 3–4, verbatim. The journal version was not read.
  - Hochman arXiv:1212.1873v6, §1.4, Thms. 1.7–1.8, and the footnote on $\dim$.
  - Feng–Hu arXiv:1002.2036v1, Defs. 2.4, 2.7, 2.9 and Thm. 2.8.
  - WSJ arXiv:1404.2258v1: Thm. 1, Thm. 2 with the remark retracting the stronger conference claim, Def. 1, Lemma 4,
    Thm. 4, §7.2. The IEEE T-IT 2016 version was not read; the eScholarship copy failed to download.
- **Computation.** Independent code, run in full; outputs above.
- **Not done.** No Lean. I did not audit the fading claim or the first referee's code.

## Dead ends

- **Hunting for a conflicting outer bound.**
  - **Candidate points.** The most dangerous points are where the formula exceeds $MN/(M+N)$ inside $K=4$,
    $[3/8,0.382)$. There, any WSJ $P_3$ bound would refute achievability.
  - **What $P_3$ contains.** $P_3=\{8/21\}\cup\{(2c-1)/(5c-2)\}$, and at all of these points the formula returns
    exactly $MN/(M+N)$.
  - **Off $P_3$.** At $11/29$ and $19/50$ no outer bound below the formula exists. Monotonicity in $M$ in fact forces
    $d/N\ge 8/29>\gamma/(1+\gamma)$ just below $8/21$ if scale invariance holds, so decomposition *cannot* be the
    answer there.

  No refutation.
- **Attacking the converse through $n$-letter AJN.** If the converse applied AJN to the $n$-letter maps $B\otimes I_n$,
  it would need condition (14) for non-product-in-time subspaces, which can fail. The Codex proof does not do this; it
  conditions per time step. The attack does not apply.

## References

- Prior attempts:
  - `attempts/mimo-interference-channel-constant-dof/2026-12-12-codex-new-r1-a.md`;
  - `attempts/mimo-interference-channel-constant-dof/2026-12-12-claude-opus-5-5-referee-dof-formula.md`;
  - `attempts/mimo-interference-channel-constant-dof/2026-12-13-claude-opus-5-5-achievability.md`.
- V. Anantharam, V. Jog, C. Nair, "Unifying the Brascamp–Lieb inequality and the entropy power inequality,"
  arXiv:1901.06619v2.
- M. Hochman, "On self-similar sets with overlaps and inverse theorems for entropy," Ann. of Math. 180 (2014);
  arXiv:1212.1873v6.
- D.-J. Feng, H. Hu, "Dimension theory of iterated function systems," Comm. Pure Appl. Math. 62 (2009);
  arXiv:1002.2036v1.
- C. Wang, H. Sun, S. A. Jafar, "Genie chains: exploring outer bounds on the degrees of freedom of MIMO interference
  networks," arXiv:1404.2258v1; IEEE Trans. Inf. Theory 62(10), 2016.
- T. Gou, S. A. Jafar, "Degrees of freedom of the K user M×N MIMO interference channel," arXiv:0809.0099.
- A. Ghasemi, A. S. Motahari, A. K. Khandani, arXiv:0909.4604.
- D. Stotz, H. Bölcskei, "Degrees of freedom in vector interference channels," arXiv:1210.2259.
- T. Liu, C. Yang, arXiv:1309.6727 (genie tree).
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 3 and Ch. 6.
