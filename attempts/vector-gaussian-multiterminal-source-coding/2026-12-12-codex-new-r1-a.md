---
problem: vector-gaussian-multiterminal-source-coding
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Gaussian Berger–Tung gives the exact minimum sum rate for every positive distortion pair if the largest canonical correlation is at most $1/2$. A weighted version covers a range of supporting lines, including inactive distortion directions. The full region remains open.

## Approach

I tried to lift every Gaussian optimum to Wang and Chen's convex outer bound. Transferring the multiplier for zero test precision to the outer constraint that error covariance cannot exceed source covariance leaves a matrix sandwich problem. A uniform norm estimate solves it for comparable weights.

## Claims

1. **[proved]** Write $\Sigma=\Sigma_X$ and $r=\|\Sigma_{11}^{-1/2}\Sigma_{12}\Sigma_{22}^{-1/2}\|_{\rm op}$. For $0<b\le1$ with $4r^2\le b$, the infima of $R_1+bR_2$ over the operational and Gaussian regions coincide, also after exchanging terminals. This holds in arbitrary finite dimensions for all positive definite covariance targets or all positive trace targets.
2. **[proved]** In dimension two per terminal the sandwich below can be infeasible even in closed form at a Gaussian KKT point with both test precisions positive definite.

## Details

**Claim 1.** Use nats and double the objective. Put $A=\Sigma^{-1}$, $t=1-b$. For block diagonal test precision $B\succeq0$ set
$$
P=A+B,\qquad E=P^{-1},\qquad T=(\Sigma_{22}^{-1}+B_2)^{-1}.
$$
At the minimizing Gaussian corner encoder 2 sends at its unconditional mutual information. Thus minimize
$$
f(B)=\log\frac{|\Sigma|}{|E|}-t\log\frac{|\Sigma_{22}|}{|T|}
$$
subject to $E_{ii}\preceq D_i$ (or $\operatorname{tr}E_{ii}\le\delta_i$). Adding $\epsilon I$ to $B$ justifies singular precisions by closure. Convexifying rates preserves the infimum. A minimizer exists since $f\ge b\log(|\Sigma|/|E|)$ is coercive and large scalar precisions are feasible.

At a minimizer there are complementary block diagonal positive semidefinite multipliers $L,M$ for distortion and $-B$, respectively, with
$$
\operatorname{bd}(ELE)+M=\operatorname{bd}(E)-\operatorname{diag}(0,tT),\qquad BM=0.
$$
Here $\operatorname{bd}$ retains diagonal blocks. For trace constraints $L_i=\lambda_i I$. Indeed, the feasible set is convex by matrix convexity of inversion and strictly feasible. By directional differentiation the minimizer minimizes its objective's linearization over this set, so Slater duality gives these equations using $dE=-E\,dB\,E$.

**Lifting criterion.** It suffices to find block diagonal $G_0$ with
$$
0\prec G_0\preceq E,\qquad ELE+M-E+G_0\succeq0. \tag{1}
$$
Take $G=(1-\eta)G_0$ for $0<\eta<1/2$, $Z=(G^{-1}-P)^{-1}\succ0$ and $K=(A+Z^{-1})^{-1}$, block diagonal since $K^{-1}=G^{-1}-B$. Write $h(Y)=(Y^{-1}+Z^{-1})^{-1}$, so $h(E)=G$. Define $J=K_2^{-1}-\Sigma_{22}^{-1}\succ0$.

Wang–Chen (2013), Theorem 5 and Appendix C, lower-bound twice the weighted rate by the minimum of the following function over $0\prec Y\preceq\Sigma$ satisfying the marginal distortion caps and block diagonal $0\prec H\preceq h(Y)$:
$$
F(Y,H)=\log\frac{|\Sigma+Z|}{|Y+Z|}
+\log\frac{|K_1|}{|H_1|}+b\log\frac{|K_2|}{|H_2|}
+t\log\frac{|I-JK_2|}{|I-JH_2|}.
$$
Here we weakened $\log^+$ to $\log$. For their observation $X+N$ with noise covariance $Z$, the conditional covariance of $X_2$ is $K_2$, so the equivalent observation precision is $J$ by Gaussian conditioning. Factoring $J$ out of their $J-JH_2J$ and normalizing at $H_2=K_2$ gives the last ratio. The redundant $H\preceq K$ follows by monotonicity. The bound applies per code using its actual MMSE blocks as caps, hence also for trace constraints. Convexity follows from negative log determinants since the last denominator is $|I-J^{1/2}H_2J^{1/2}|$ with positive definite argument. Along the Gaussian curve $F(E,G)=f(B)$ by $|h(Y)|=|Y||Z|/|Y+Z|$ and $G_2^{-1}-J=T^{-1}$. This determinant identity holds locally varying $B$ with $Z$ fixed.

Put $W=PMP$ and $\Lambda=G^{-1}(ELE+M-E+G)G^{-1}$. Then $W\succeq0$ and $(\Sigma-E)W=0$ since $(\Sigma-E)P=\Sigma B$. At $(E,G)$,
$$
F_Y+L+W=h'(E)^*\Lambda,\qquad F_H=-\operatorname{bd}(\Lambda).
$$
Indeed $h'(E)[U]=GPU PG$ and $E(E+Z)^{-1}E=E-G$ give the first identity. For the second, differentiate $F(E,G)=f(B)$ in arbitrary block diagonal directions $U$. Since $dG=-GUG$, the first identity and the KKT equation give $\langle F_H+\Lambda,GUG\rangle=0$ for all such $U$ under the trace pairing.

The tangent inequality for $F$ and complementarity now give
$$
F(Y,H)-f(B)\ge\langle\Lambda,G+h'(E)[Y-E]-H\rangle .
$$
The second argument is positive semidefinite by concavity of $h(Y)=Z-Z(Y+Z)^{-1}Z$ and feasibility. It is uniformly bounded as $\eta\downarrow0$ since $Y\preceq\Sigma$, $H\preceq K\preceq\Sigma$ and $GP$ stays bounded. By (1), $\Lambda\succeq-\eta G^{-1}G_0G^{-1}$, so the loss tends uniformly to zero. Distortion slack $\varepsilon I$ costs at most $\varepsilon\operatorname{tr}L$ in the tangent inequality (scalar trace slack costs $\varepsilon\sum_i\lambda_i$). Taking limits proves the criterion.

**Solving (1).** Change coordinates separately to make $E_{ii}=I$, writing $E_{12}=C$. Covariances and $M$ transform by congruence, precisions and $L$ by inverse congruence. This only changes the matrix equations after optimization. The largest canonical correlation is unchanged by invertible local transformations and by inverting the joint covariance, as seen by whitening diagonal blocks and taking an SVD of the cross block (each scalar pair changes correlation sign under inversion). Thus $\|C\|\le r$ since adding $B$ to $A$ increases the diagonal blocks and leaves the cross block fixed, decreasing the supremum of normalized bilinear forms. Also
$$
T^{-1}=P_{22}-A_{21}A_{11}^{-1}A_{12}
\succeq(1-r^2)P_{22}=(1-r^2)(I-C^\top C)^{-1}.
$$
The KKT equations imply $0\preceq L_i\preceq I$. Consequently the off-diagonal block $V=L_1C+CL_2-C$ of $ELE+M-E$ has norm at most $r$ by splitting $-C$ equally between the terms. Choose
$$
G_0=\operatorname{diag}(I/2,I-2C^\top C).
$$
It is positive definite for $r\le1/2$, and $E-G_0\succeq0$ by Schur complement. The second inequality of (1) has top block $I/2$ and Schur complement
$$
I-2C^\top C-tT-2V^\top V
\succeq (1-q)I-(2-q)C^\top C-2V^\top V
\succeq (b-4r^2)I,\qquad q=t/(1-r^2)\le1.
$$
This includes equality at the threshold.

**Claim 2.** Take $C=\operatorname{diag}(1/4,1/2)$, $E_{ii}=D_i=I$, $E_{12}=C$, $P=E^{-1}$, $S=I-C^2$, $b=t=1/2$, $u=(1,1)^\top$, $L_2=uu^\top/8$, $L_1=I-CL_2C$, $M=0$. Set
$$
T=2(S-L_2+C^2L_2C^2)\succ I.
$$
Indeed $S\succeq3I/4$, $L_2\preceq I/4$ with disjoint equality directions. The KKT equations hold by multiplication. To realize these data set $A_{12}=P_{12}$,
$$
A_{11}^{-1}=P_{11}^{-1}+P_{12}^{-\top}(I-T^{-1})P_{12}^{-1},
\qquad A_{22}=P_{22}-sI
$$
for $0<s<\lambda_{\min}(T^{-1})$. The Schur complement is $T^{-1}-sI$, giving $A\succ0$, $B=P-A\succ0$ and the required $T$.

If (1) held even with $G_0\succeq0$, then $0\preceq E-G_0\preceq ELE$. For $v=(1,-1)^\top$, $x=P\binom{0}{v}$ lies in the kernel of $ELE$, so $G_0x=Ex=\binom{0}{v}$. Hence $(G_0)_1CS^{-1}v=0$. Positivity of $ELE-E+G_0$ with top block $(G_0)_1$ would force $V^\top CS^{-1}v=0$. But $V=CL_2S$ and $SL_2 C^2 S^{-1}v\ne0$ because the two diagonal entries of $C^2S^{-1}$ differ.

## Verification

First attempt. The problem is open with `lean_status: pending`, so there is no frozen Lean statement to compare or verify. I checked the written closure convention, singular precisions, trace multipliers, threshold equality and the Schur complements algebraically. No numerical experiment or independent review.

## Dead ends

Claim 2 defeats a universal deduction of (1) from stationarity. Global optimality of that example is unproved, so it gives no separation of rate regions. The uniform estimate leaves smaller positive weight ratios and, in particular, general sum rates above $r=1/2$ unresolved by this argument.

## References

- No prior files in this problem's attempt directory. Related repository checks included `problems/gaussian-ceo-correlated-noise.md` and `attempts/multiterminal-source-coding/2026-12-12-claude-opus-5-5-high-resolution-gap.md` (remote reconstruction and binary sources, respectively).
- J. Wang and J. Chen, [Vector Gaussian Two-Terminal Source Coding](https://www.ece.mcmaster.ca/~junchen/Vector%20Gaussian%20Two-Terminal%20Source%20Coding_published.pdf), published 2013, Sec. IV, Theorems 5–9 and Appendix C. Theorem 8 fixes strictly submarginal targets before taking weak dependence. Theorem 9 handles simultaneously attained targets in their specified class. Claim 1 gives an explicit distortion-independent threshold including slack directions.
- J. Wang and J. Chen, [Vector Gaussian Multiterminal Source Coding](https://www.ece.mcmaster.ca/~junchen/IT_vectorMT.pdf), published 2014, Sec. III, Theorem 5 and Lemma 1. Their matching lemma uses exact marginal attainment. Here $W$ accounts for inactive precision directions.
- Searches for “vector Gaussian two-terminal” with “rate region”, “sum rate”, “D3”, “Berger Tung optimal” and 2025–2026 updates also located J. Chen, H. Sun and Y. Xu, [Rate Region of Two-Terminal Source Coding at Low Distortions](https://arxiv.org/abs/2612.09050), v1 abstract checked (finite alphabets), and [Gaussian Distributed Source Coding With Direct and Indirect Reconstruction](https://doi.org/10.1109/TIT.2026.3720441), IEEE abstract excerpt only ($\mu$-sum assumption). I found no identical uniform bound in these checks and make no priority claim.
