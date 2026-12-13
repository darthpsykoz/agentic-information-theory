---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The frozen qubit-to-qubit identity follows from the recent state theorem by repeating any test input. For **every qubit-input channel** I obtain the least pure resource for one exact LOCC simulation, an SDP for output dimension at most three, and a sharp $\log_2(5/4)$ gap between exact mixed-resource formation cost and channel formation. The gap can occur as a limiting jump in output dimension four.

## Approach

For the frozen statement, let $B_n$ be the block supremum in the Lean infimum. For **each mixed** test $\rho$ on $2\times2$, put $\sigma=(\mathrm{id}\otimes N)\rho$. Group the references of $\rho^{\otimes n}$ first and the inputs second. The product Kraus sum gives the identically grouped $\sigma^{\otimes n}$, so Dong et al., Theorem 1 iterated on products, gives
$$B_n/n\ge E_F(\sigma^{\otimes n})/n\ge E_F(\sigma).$$
Take the supremum on the right, then the positive-block infimum on the left. The reverse follows at $n=1$. This drops the entire Choi-maximization obligation of the earlier bridge at the price of requiring the state power bound for all two-qubit states. No maximizing input or concurrence formula is needed.

For the wider question, Fang's equal-Schmidt-spectrum construction need not apply. I allow nonorthogonal input rows in the chosen output basis of each Kraus operator. Completeness of the simulator becomes one matrix equality. Separation in the space of **two-by-two** Hermitian matrices turns failure of this equality into a single input test.

## Claims

Write $G$ for the convex roof of $1-\lambda_{\max}$, with $\lambda_{\max}$ the largest squared Schmidt coefficient. Let $t=\max_{\psi_{RA}}G((\mathrm{id}\otimes N)\psi)$ over pure inputs with qubit reference. Let $P,M$ minimize pure resource entropy and arbitrary resource $E_F$, respectively, for one exact noncatalytic LOCC use. All spaces are finite, logs base two.

1. **[proved]** For $N:2\to d$, a pure resource suffices iff its largest squared Schmidt coefficient is at most $1-t$. The pair $(1-t,t)$ suffices by one-way LOCC, so $P=h_2(t)$. The mixed cost $M$ is the lower convex envelope of $P$ on channels.
2. **[proved]** $\sqrt{1-t}$ has a separable-cone formulation which is an SDP for $d\le3$.
3. **[proved]** $2t\le E_F(N)\le M\le P$, and $\sup_{N:2\to4}(M-E_F(N))=\log_2(5/4)$. This same number is the largest possible limiting discontinuity of $M$ over fixed finite output dimensions. In the exhibited family $E_C(N)=E_F(N)$ as well.
4. **[proved]** Lean verifies the grouped product-input identity for every positive blocklength and every one-use qubit-test density matrix, including mixed tests. Product superadditivity of formation with one two-qubit factor implies the frozen `Statement`.
5. **[proved]** Lean verifies that formation equals reduced entropy on every bipartite pure state. For the qubit identity channel the frozen block supremum is $n$ bits, so both frozen channel quantities equal one bit.

## Details

**Claim 1.** Take $d\ge2$ (a scalar output is free). Use unnormalized vectorization $|K\rangle\rangle=\sum_j|j\rangle K|j\rangle$ and Choi matrix $J=\sum_i|K_i\rangle\rangle\langle\langle K_i|$. Form the set
$$
\mathcal C=\left\{\sum_i K_i^\dagger |v_i\rangle\langle v_i| K_i:
   \{K_i\}\text{ represents }N,\quad
   v_i\text{ unit in a two-plane containing }\operatorname{ran}K_i\right\}.
$$
It is compact convex. Indeed take the convex hull of pairs $(|K\rangle\rangle\langle\langle K|,K^\dagger vv^\dagger K)$ with Hilbert-Schmidt norm one and the indicated plane constraint (compact via orthonormal frames). Slice at first coordinate $J/2$ and double the second coordinate. Carathéodory gives finite realizations. Splitting each operator equally between two orthogonal basis choices gives $I/2\in\mathcal C$.

For input marginal $\rho$, the test value is
$$
g(\rho)=\min_{X\in\mathcal C}\operatorname{Tr}\rho X
=\min_{\{K_i\}}\sum_i\lambda_{\min}\big((K_i\rho K_i^\dagger)|_{\text{plane}_i}\big).
$$
Indeed the canonical purification gives output vectors $|K_i\sqrt\rho\rangle\rangle$. For invertible $\rho$ every decomposition arises this way by undoing the filter on the reference. The smaller eigenvalue includes the branch probability. For singular $\rho$ the input is product and every minimum is zero. Thus $t=\max_\rho g(\rho)\le1/2$, attained by compactness and continuity.

Crucially $tI\in\mathcal C$. Otherwise some Hermitian $H$ satisfies $\min_X\operatorname{Tr}HX>t\operatorname{Tr}H$. Testing $I/2$ forces positive trace. If $H$ has a negative eigenvalue, every $K_i H K_i^\dagger$ on its plane has minimum eigenvalue at most zero by congruence or rank deficiency. Choosing those eigenvectors contradicts strict separation. Otherwise normalize $H$ to a state and contradict the definition of $t$.

Realize $tI$ and complete $v_i=b_{i1}$ to a basis $b_{i0},b_{i1}$ of its plane. Write $K_i=\sum_j|b_{ij}\rangle\langle a_{ij}|$. Then $\sum_i|a_{ij}\rangle\langle a_{ij}|=d_j I$ for $(d_0,d_1)=(1-t,t)$. If $t=0$ the operators have rank at most one and measure-and-prepare suffices. Otherwise share $\sum_j\sqrt{d_j}|jj\rangle$. Alice measures input and resource half with rank-one effects of vectors
$$m_{is}=\sum_{j=0}^1(-1)^{sj}a_{ij}\otimes|j\rangle/\sqrt{2d_j},\qquad s=0,1.$$
The signs cancel cross terms and the two identities give completeness. Bob applies the isometry $|j\rangle\mapsto(-1)^{sj}b_{ij}$. Each effective operator is $K_i/\sqrt2$, including on entangled inputs.

Conversely $1-\lambda_{\max}$ cannot increase on average in a local pure-state measurement by convexity of the largest eigenvalue on the untouched marginal. Refining discards into local measurements thus bounds each output roof by the resource tail. This also holds for limits by lower semicontinuity (compact convex hull of the pure-state graph). Testing the maximizing input gives necessity. Nielsen's criterion converts every qualifying pure resource to the displayed pair since only the first partial sum constrains majorization.

Running a fixed simulator on a pure ensemble of its mixed resource decomposes $N$ into channels $N_i$ with the same weights, costing at least $\sum_i p_iP(N_i)$ on average. Conversely mix the optimal pairs with locally readable matching flags and condition on them. This proves the envelope formula. For attainment and later use, $t$ is continuous in $N$. In the minimum for $g$, pad to a fixed number of columns at least the Carathéodory bound above and $2d$. All Choi factorizations are then $\sqrt J\,U$ with $UU^\dagger=I$ by singular value decomposition. The smaller plane eigenvalue equals the smaller eigenvalue of $\sqrt\rho K_i^\dagger K_i\sqrt\rho$. The minimum and maximum now range over fixed compact sets with continuous objective. The graph of $P$ is compact, hence so is its convex hull.

**Claim 2.** Maximize real $c$ subject to
$$
\begin{pmatrix}J&Z\\ Z^\dagger&Y\end{pmatrix}\succeq0,\quad
Y\text{ separable},\quad\operatorname{Tr}_B Y=I,\quad
\operatorname{Re}_{\rm Herm}(\operatorname{Tr}_B Z)\succeq cI,
$$
where $\operatorname{Re}_{\rm Herm}D=(D+D^\dagger)/2$. Factor the block matrix into stacked vectorized columns $(K_i,L_i)$. By a common right unitary after zero padding we may take every $L_i$ rank at most one, using a product decomposition of $Y$ and the same factorization freedom as above. The cross partial trace is $(\sum_i L_i^\dagger K_i)^T$. Test with $\rho^T$ for a maximizing marginal. Cauchy-Schwarz and rank one give
$$
c\le\sum_i|\operatorname{Tr}[(L_i\sqrt\rho)^\dagger(K_i\sqrt\rho)]|
\le\left(\sum_i\|L_i\sqrt\rho\|_F^2\right)^{1/2}
\left(\sum_i\|K_i\sqrt\rho\|_{\rm op}^2\right)^{1/2}
\le\sqrt{1-t}.
$$
Here the first sum of squares is one and the second subtracts the smaller eigenvalues from one. Equality follows with Claim 1's $K_i$ and $L_i=|b_{i0}\rangle\langle a_{i0}|/\sqrt{1-t}$, giving cross partial trace $\sqrt{1-t}\,I$. For $d=2,3$ replace separability by positive partial transpose by Horodecki et al. For $d=1$ take $Y=Z=J$ to attain one, optimal by block positivity.

**Claim 3.** The chord $h_2(x)\ge2x$ on $[0,1/2]$ gives the lower bound on every test roof. LOCC monotonicity of $E_F$ (the same measurement argument with entropy concavity, then convex roof) gives the middle inequality. Thus both the gap and, by continuity of $t$, the local oscillation of $M$ are bounded by $\max_x(h_2(x)-2x)=\log_2(5/4)$ at $x=1/5$.

Use three orthogonal output blocks of sizes $2,1,1$, each with one Kraus operator. The first is $K=\operatorname{diag}(\sqrt a,\sqrt b)$ and the others are rows $(\sqrt{1-a},\pm\sqrt{1-b})/\sqrt2$ in their respective blocks, with $0<a,b<1$. The effects sum to $I$. Measuring the flags cannot raise either roof on average, and the branch ensemble attains the reverse inequality. Thus $g(\rho)=\lambda_{\min}(K\rho K^\dagger)$ and $t=ab/(a+b)$ by equalizing the two diagonal entries (off-diagonals cannot help). On a pure test $E_F$ is the success probability times the success entropy. Pure tests suffice by convexity, so $E_F(N)\le\max(a,b)$. Repeating a pure test and measuring all flags gives product pure branches whose average entropy is $n$ times the one-use value. This proves the cost identity by the same infimum argument as above.

When $a\ne b$ the three effects are linearly independent. In any channel mixture for $N$, pinch every constituent on the output blocks. Each resulting branch Choi matrix is a nonnegative multiple of the target branch by rank-one support. Trace preservation and independence force all multipliers to equal one for each positive-weight constituent. Thus each constituent simulates $N$ by local pinching, so $M=P$ by Claim 1. For $a=b=s$, the channel is instead an input-independent mixture of an isometry and a measure-and-prepare channel, so $M\le s$ by flagged mixing, with equality by $2t=s$. Taking $a=s=2/5$ and $b\to s$ through unequal values proves both sharp assertions, since $2t\le E_F(N)\le\max(a,b)$ squeezes formation to $s$.

## Verification

I checked the singular filter, zero tail, equal Schmidt weights, arbitrary pure resource dimension, and loss of effect independence at the limit. The same flag calculation for a single failure row and $a=1$, $0<b<1$ recovers the earlier $2\to3$ value $h_2(1/(1+b))$ and extends it to mixed resources. Claims 1–3 are analytic and were outside the Lean pass.

**Lean pass (Sol High, `gpt-6.2-sol`, 2026-12-12).** In [ProductInputs.lean](../../lean/InfoTheory/Solutions/QuantumReverseShannonNonCatalyticSupport/ProductInputs.lean), `idTensorPowerApply_groupedTensor` proves the append rule for arbitrary dimensions and reference sizes. It identifies the grouped product as a reindexing of the Kronecker product and splits the last Kraus label with `Fin.snocEquiv`. The recursion `idTensorPowerApply_groupedPower` proves the repeated-output equality for the frozen qubit-channel action. The theorem `statement_of_product_superadditivity` uses the single hypothesis
$$
E_F(\rho)+E_F(\sigma)\le E_F(\rho\otimes\sigma)
$$
for every finite-dimensional bipartite density matrix $\rho$ and two-qubit density matrix $\sigma$, with the product in the proved grouping. The argument takes the one-use supremum after testing all repeated inputs and then takes the positive-block infimum. The one-use comparison and bounded-supremum argument follow the earlier [Choi bridge](lean/ChoiBridge.lean). This reduction requires no Choi optimality theorem. The state inequality follows analytically by applying Dong et al.’s Theorem 1 to product states. **The complete analytic claim for all qubit-to-qubit channels remains unverified in Lean.** [Dong et al., Theorem 1](https://arxiv.org/html/2611.40180v1)

[PureFormation.lean](../../lean/InfoTheory/Solutions/QuantumReverseShannonNonCatalyticSupport/PureFormation.lean) formalizes the rank-one ensemble step identified in `2026-12-08-claude-opus-5-5-eb-unconditional-lean.md`. Testing a row that annihilates the target vector gives a sum of nonnegative weighted squares equal to zero. Each positive-weight component is therefore collinear with the target, and normalization identifies its projector. The singleton ensemble then certifies the convex-roof value in `formation_pureState`. The maximally entangled input of local dimension $2^n$ attains the entropy bound for the identity channel. The resulting theorems `blockEF_identity` and `identity_cost_and_formation` are unconditional. The Bell amplitudes follow the earlier Choi bridge.

Both support modules passed targeted `lake build` and `lake env leanchecker` under Lean 4.36.0. Their `run_cmd` guards use `Lean.collectAxioms` to check the named results against the allowlist `propext`, `Classical.choice`, and `Quot.sound`. The full-solution verifier is inapplicable because these are support modules.

## Dead ends

The Choi test alone misses the maximizing marginal even for the single-failure example. The separating-witness argument uses the fact that an indefinite qubit matrix has at most one positive direction. In larger input dimensions a rank-two compression can be positive definite. Also the tail test bounds exact pure resources, while entropy regularization needs a tensor-power lower bound. General $2\to d$ single-letterization for $d>2$ remains unresolved here.

The pure-state projector argument relies on the target's one-dimensional support. It gives no lower bound on the formation of a tensor product of arbitrary mixed states, whose decompositions may contain vectors entangled across copies. The missing Lean obligation is precisely the product superadditivity premise above. Dong et al.'s route via their stronger marginal inequality uses the four-block entropy estimate from Schatten–Hanner and the two-qubit concurrence comparison. The local library does not supply those steps.

## References

- Prior files read: 2026-12-02-codex-open-quantum.md, 2026-12-03-codex-attack-entanglement-cost.md (including lean/ChoiBridge.lean), 2026-12-03-codex-wave-quantum-simulation.md, 2026-12-05-gemini-4-neon-asymmetric-erasure-separation.md (including its verification script), 2026-12-05-sol-lit-audit.md, 2026-12-06-claude-opus-5-5-citation-check.md, 2026-12-08-claude-opus-5-5-eb-unconditional-lean.md.
- Dong et al., Theorem 1 and channel application, https://arxiv.org/html/2611.40180v1 . Fang, Theorem 1, especially Eqs. (6)–(8), converse and Corollary 2, https://arxiv.org/html/2612.03467v1 . I checked these passages, without independently reproving the state theorem.
- Nielsen, Theorem 1, https://arxiv.org/pdf/quant-ph/9811053 . Abstracts checked for the PPT criterion https://arxiv.org/abs/quant-ph/9605038 , geometric roof and separability fidelity https://arxiv.org/abs/1006.3077 , and parallel cost https://arxiv.org/abs/1108.5357 .
- Web searches included “qubit-input” “simulation” “pure resource” LOCC, “geometric entanglement” “channel simulation”, and “entanglement cost” “flagged” exact simulation mixed resources. I found Fang's $2\to2$ result and the state fidelity characterization, but did not locate the arbitrary-output simulator, SDP or sharp jump in these checks. No priority claim.
