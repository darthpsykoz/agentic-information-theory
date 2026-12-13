---
problem: holevo-additivity-qubit-channels
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Kitamura and Wu already report the affirmative answer for all qubit channels, including arbitrary finite-dimensional partners. I derive the stated result from their block entropy inequality and obtain a quantitative refinement for channels with positive definite Choi matrix. For every nonconstant such channel, **every positive-weight signal in every optimal tensor-power ensemble is a pure product**.

## Approach

Additivity guarantees the existence of product optimizers. To test whether entangled signals can tie, reserve some completely depolarizing noise before applying Wu's decomposition. The resulting entropy surplus controls information on the partner. Three Pauli measurements transfer this control to the qubit uniformly in the partner dimension.

## Claims

1. **[proved]** By the cited preprint results, any qubit-to-qubit channel $N$ satisfies $\chi(N\otimes M)=\chi(N)+\chi(M)$ for every finite-dimensional channel $M$. Hence $\chi(N^{\otimes n})=n\chi(N)$ and $C(N)=\chi(N)$. Minimum output entropy also adds for this pair.
2. **[proved]** Let $\lambda$ be the least eigenvalue of the unnormalized Choi matrix of $N$ (trace two), $k=2\lambda^2/(3+2\lambda^2)$, and $s$ the largest singular value of its Bloch linear part. For every ensemble $\mathcal E=\{p_x,\rho_x\}$ on $n\ge1$ qubits, with site marginals $\rho_{x,j}$,
   $$
   n\chi(N)-\chi(N^{\otimes n};\mathcal E)
   \ge \frac{2ks^2}{\ln 2}\sum_x p_x\max_j\det\rho_{x,j}.
   $$
   Thus the product conclusion holds when $\lambda s>0$. Replacing the maximum by a sum with any positive channel-dependent constant independent of $n$ fails in general.

## Details

**Claim 1 and the reserved noise.** Write $F_L(a)$ for the minimum average output entropy over pure decompositions of $a$, and $h_L(a)=S(L(a))-F_L(a)$. Compactness of the convex hull of the pure-state entropy graph gives finite attainment. Refinement by concavity allows mixed components as well, and $\max_a h_L(a)=\chi(L)$. Entropies are in bits.

For any joint input $\rho$ with marginals $a,b$, set $\omega=(N\otimes M)(\rho)$ and
$$
g=S(\omega)-F_N(a)-F_M(b).
$$
I show $g\ge 2\lambda h_M(b)$. Subtract $X\mapsto\lambda I\operatorname{Tr}X$ from $N$. The remainder is CP and scales trace by $1-2\lambda$. Apply Wu's Lemma 5.1 to the normalized remainder and rescale, taking zero remainder if $2\lambda=1$. In a suitable output basis this gives
$$
N(X)=KXK^*+\sum_{i=0}^1 |i\rangle\langle i|\operatorname{Tr}(E_iX),
\qquad K=\sum_i |i\rangle\langle u_i|,\qquad E_i\ge\lambda I.
$$
Indeed for orthogonal columns $(z,w)^t,(-\bar w,\bar z)^t$ the off-diagonal matrix unit has entries homogeneous in $z,w$ alone. Its image under the adjoint has determinant a binary quartic, zero somewhere on the complex projective line. Thus the positive adjoint Choi matrix has off-diagonal block $B$ of rank at most one. With upper diagonal $A$, factor $(A^+)^{1/2}B=uv^*$ with $u$ unit for nonzero $B$ and $A^+$ the pseudoinverse. Positivity gives $\operatorname{ran}B\subseteq\operatorname{ran}A$ and $vv^*=B^*A^+B$ bounded by the lower diagonal by the Schur complement. Taking rows from $A^{1/2}u,v$ leaves positive diagonal residuals. For $B=0$ take $K=0$.

Put $R_i=|u_i\rangle\langle u_i|$, $b_D=\operatorname{Tr}_A[(D\otimes I)\rho]$, $t_D=\operatorname{Tr}b_D$, $r_i=t_{R_i}$ and $y_i=t_{E_i}$. Wu's Theorem 3.1, (3.4) with all Schur weights one, applied to $H=(K\otimes I)(\mathrm{id}\otimes M)(\rho)(K^*\otimes I)$ and $W_i=M(b_{E_i})$, gives
$$
S(\omega)\ge S\begin{pmatrix}r_0+y_0&\sqrt{r_0r_1}\\
\sqrt{r_0r_1}&r_1+y_1\end{pmatrix}
+\sum_D t_D S(M(b_D/t_D)),
$$
where the list is $R_0,R_1,E_0,E_1$ and zero weights are dropped.

The scalar matrix entropy is at least $F_N(a)$. Take a chord through $a$ preserving both $R_i$ expectations (two real linear constraints in three Bloch dimensions), or take $a$ itself if pure. At each pure endpoint the output off-diagonal has modulus $\sqrt{r_0r_1}$. Align its phase by a diagonal unitary and average to obtain the displayed matrix, then use concavity. In the partner sum split each $E_i$ into $\lambda I$ and $E_i-\lambda I$ using concavity. The reserved terms give $2\lambda S(M(b))$. The remaining subnormalized inputs sum to $(1-2\lambda)b$ by trace preservation, hence contribute at least $(1-2\lambda)F_M(b)$. This proves the surplus even for mixed $\rho$.

For a joint ensemble, subadditivity on its average output and convexity of both roofs give
$$
\chi(N\otimes M;\mathcal E)\le h_N(\bar a)+h_M(\bar b)-\sum_x p_x g_x.
$$
Product ensembles attain the sum of capacities. Taking $M=N^{\otimes(n-1)}$ proves the power identity by induction and the capacity follows by the defining limit. Each roof dominates its channel minimum output entropy, with product minimizers giving equality for the pair.

**Claim 2.** Assume $\lambda>0$. Put $\tau=M(b)$, $\sigma=N(a)\otimes\tau$, $X=\omega-\sigma$, $T=I\otimes\tau$, restricting the partner to the support of $\tau$. Then $Z_t=\sigma+tX\ge\lambda T$ for $0\le t\le1$ by the CP subtraction above. For each of the three Pauli dephasings $P_j$ on the output qubit, $P_j Z_t\le T$ since its two positive diagonal blocks sum to $\tau$. I claim
$$
I(\omega)=D(\omega\Vert\sigma)
\le \lambda^{-1}\sum_{j=1}^3 D(P_j\omega\Vert P_j\sigma)
\le (3/\lambda) h_M(b).
$$
Each measured divergence is the Holevo information of a partner ensemble of average input $b$, obtained by pulling the two measurement effects back through $N^*$.

For the first inequality use
$$
Q_Z(Y)=\int_0^\infty\operatorname{Tr}[Y(Z+uI)^{-1}Y(Z+uI)^{-1}]\,du.
$$
This decreases with $Z$ in positive order for Hermitian $Y$ because the vectorized quadratic form uses the tensor product of the inverse transpose and the inverse, both positive and order reversing. Also $Q_{cZ}=Q_Z/c$ for $c>0$. Differentiating the resolvent integral for $\ln Z$ gives $Q_Z$ as the Hessian of $\operatorname{Tr}Z\ln Z$, so Taylor's formula gives $(\ln 2)D(\omega\Vert\sigma)=\int_0^1(1-t)Q_{Z_t}(X)\,dt$. Since $\operatorname{Tr}_{\rm qubit}X=0$, $X$ is the sum of its three Pauli components $P_jX$, mutually orthogonal for $Q_T$ because the resolvent acts trivially on the qubit. Thus
$$
Q_{Z_t}(X)\le\lambda^{-1}Q_T(X)
=\lambda^{-1}\sum_j Q_T(P_jX)
\le\lambda^{-1}\sum_j Q_{P_jZ_t}(P_jX).
$$
Integration proves the comparison. Now $g+I(\omega)=h_N(a)+h_M(b)$ and $g\ge2\lambda h_M(b)$ imply $g\ge k(h_N(a)+h_M(b))$.

On the Bloch ball the entropy $H_2((1+|v|)/2)$ has Hessian at most $-I/\ln 2$ by radial differentiation ($\operatorname{atanh}r\ge r$), with boundary inequalities by continuity. Decompose $a$ along a chord parallel to a top right singular vector of the Bloch linear part. The input variance is $1-|v_a|^2=4\det a$ and the output variance is $s^2$ times this. Strong concavity gives $h_N(a)\ge 2s^2\det a/\ln 2$.

For each signal separately, isolate any one site as the qubit and apply the surplus bound with the remaining uses as partner. Claim 1's pointwise bound gives $F_{N^{\otimes m}}(b)\ge\sum_j F_N(b_j)$ by induction, averaging over pure decompositions and using convexity. Hence the signal entropy is at least the sum of its single-site roofs plus the largest site penalty (for $n=1$ use $h_N$ directly). Apply subadditivity to the ensemble average and convexity to the roofs as before. This proves Claim 2, including the trivial $\lambda=0$ bound. Pure one-site marginals force a product by support.

## Verification

The checkout had open status and no earlier attempt for this problem. With `lean_status: pending` there is no frozen Lean statement to compare or certify. I checked the mathematical quantifiers, singular Schur complement, zero weights, arbitrary mixed signals and the direction of both resolvent comparisons. The external proofs are preprint-level inputs. I did not rebuild their Lean projects or independently prove the block entropy inequality. No priority claim is made.

## Dead ends

Summing the site bounds would count shared uncertainty repeatedly. Take computational-basis measurement followed by a binary symmetric channel of crossover $0<q<1/2$ and diagonal output. Here $\lambda=q$, $s=1-2q$, and $\chi=1-H_2(q)$ by the classical binary formula. Use the uniform ensemble of $(|z\rangle\pm|\bar z\rangle)/\sqrt2$ for one representative of each complementary bit-string pair and both signs, $n\ge2$. Its average is maximally mixed. Each output mixes two product distributions of entropy $nH_2(q)$, hence has entropy at most $1+nH_2(q)$. The total deficit is at most one bit while the determinant sum is $n/4$.

For singular Choi matrices the subtraction leaves no positive reserve. Classifying ties there remains outside this argument. The identity channel admits optimal entangled orthonormal bases, so universal strictness is false. The arbitrary-input qubit-output question is separate.

## References

- No prior filenames under this problem. Related `attempts/classical-capacity-additivity-threshold/2026-12-03-codex-attack-classical-capacity.md`, Claim 1, already identified Wu's fixed-input consequence for minimum entropy and the quartic argument.
- [K. Kitamura, Strong Holevo additivity for qubit channels](https://github.com/KitaKen1/qubit-strong-additivity). Checked the project README's strong and power theorem statements, four-block inequality, two-expectation construction and verification scope. Its natural logarithms rescale both sides equally.
- [P. Wu, arXiv:2610.40585v1](https://arxiv.org/html/2610.40585v1), §§2–3 and 5–6. Checked the ensemble criterion, Theorem 3.1 and its dependence on Lemmas 3.2–3.3, Lemma 5.1 and Theorem 5.2 through (5.12). The all-ones inequality is the external step used here.
- [A. S. Holevo and M. E. Shirokov, quant-ph/0306196](https://arxiv.org/pdf/quant-ph/0306196), Eq. (2) on the constrained Holevo function. [M. E. Shirokov, quant-ph/0402178v3](https://arxiv.org/pdf/quant-ph/0402178), Corollary 7 and following discussion on possible entangled optimizers.
- Searched for “strong Holevo additivity” with qubit channels, Kitamura, Wu, errors and counterexamples, then for stability, strictness and entangled optimal ensembles. The cited results give additivity or restrictions on optimal marginals. I did not find the partner-independent determinant penalty in them.
