---
problem: gaussian-ic-feedback-capacity
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an exact sum capacity for a two-parameter family with unequal powers and gains, and characterize when the Gaussian cut-set sum bound below is tight. The symmetric slice recovers Kramer's 2004 theorem. A separate entropy-power bound improves the Suh–Tse outer region at a weak-interference point.

## Approach

I tried to attain the cooperative receiver converse with two local linear estimators. Comparing both Suh–Tse genie bounds to the joint determinant forces the centralized estimator to be diagonal at equality. This determines the powers and lets each encoder implement its component of the centralized update.

Write $P=P_1,Q=P_2,s=h_{12},t=h_{21},d=1-st$ and use bits per real use. For $P,Q>0$ define
$$
H=\begin{pmatrix}1&s\\t&1\end{pmatrix},\quad
K=\begin{pmatrix}P&c\\c&Q\end{pmatrix},\quad L=PQ-c^2,\quad
V=I+HKH^T,\quad V_i=V_{ii},\quad D=\det V,
$$
$$
U_1=1+(1+t^2)L/Q,\quad U_2=1+(1+s^2)L/P,\quad
B=\max_{|c|\le\sqrt{PQ}}\tfrac12\log_2
\min\{D,\min(U_1,V_1)\min(U_2,V_2)\}.
$$

## Claims

1. **[proved]** For positive powers and nonzero cross gains the sum capacity equals $B$ **if and only if** $0<st<1$ and
   $$
   P=\frac{s(s+t)}{t^2d^2},\qquad Q=\frac{t(s+t)}{s^2d^2}.
   $$
   Then the unique maximizing rate pair is $R_i=\tfrac12\log_2 U_i$ at $c=(s+t)/d^2$. In particular $(P,Q,s,t)=(24,3,1,1/2)$ gives $(2,1)$.
2. **[proved]** At the same covariance as the cut bounds every achievable pair satisfies
   $$
   R_2+f_t(R_1)\le\tfrac12\log_2 V_2,\qquad
   f_t(x)=\tfrac12\log_2\frac{1+t^2 2^{2x}}{1+t^2},
   $$
   and its mirror. Together with the individual cuts these imply both Suh–Tse sum inequalities. At SNR $100$, INR $1$ they give sum capacity strictly below $\log_2 72$, even though the Suh–Tse Theorem 3 bounds together with the joint cut admit that sum.

## Details

**1. Converse.** For any code use $c=n^{-1}\sum_i E[X_{1,i}X_{2,i}]$. The average input second-moment matrix is bounded above by $K$ in positive semidefinite order. Fano and the chain rule give
$$
2^{2R_i}\le\min(U_i,V_i),\qquad
2^{2(R_1+R_2)}\le D
$$
in the limit. Indeed, given both messages and past outputs the fresh output entropy is that of the two noises. Bound joint output entropy by Gaussian maximality and log-det concavity. For user 1 give both outputs and $M_2$ to its decoder. Given $M_2$ and both pasts, $X_2$ is known, so subtract the contribution of $X_2$ and predict $X_1$ by $cX_2/Q$. The residual has average second moment at most $L/Q$, giving $U_1$. Using the intended output alone gives $V_1$ since conditioning also on both messages and pasts leaves fresh noise. Exchange users for the other bounds. Compactness of the covariance interval and continuity preserve simultaneous inequalities under closure.

For a **reference** Gaussian input with covariance $K$, write $v_G$ for conditional variance. The two further bounds are
$$
2^{2(R_1+R_2)}\le V_2 v_G(Y_1\mid Y_2,X_2)
=V_2\frac{U_1}{1+t^2 L/Q}
\quad\text{and its mirror}.
$$
Indeed add $I(M_2;Y_2^n)$ and $I(M_1;Y_1^n,Y_2^n\mid M_2)$. The sum is
$h(Y_2^n)+h(Y_1^n\mid Y_2^n,M_2)-nh(Z_1,Z_2)$.
In the conditional term $X_{2,i}$ is known. Subtract from $Y_{1,i}$ its reference linear prediction based on $(Y_{2,i},X_{2,i})$ and drop conditioning. Gaussian maximality and Jensen give the displayed bound since the average squared residual is at most its reference value. No Gaussian code assumption enters.

Suppose equality with $B$ holds. Its witnessing $c$ is interior since the endpoints give zero and $c=0$ gives positive sum. Both mixed products $V_2 U_1,V_1 U_2$ strictly exceed $2^{2B}$ by the genie bounds. Also $V_1V_2\ge D$. Thus $D$ must be active. Otherwise moving slightly toward zero strictly increases $U_1U_2$ while preserving slack, and at zero $D\le U_1U_2$ since the difference $U_1U_2-D$ there is $(s+t)^2PQ$.

Now $D=V_2 v_G(Y_1\mid Y_2)$ forces equality after additionally conditioning on $X_2$, and likewise in reverse. By Gaussian regression the estimate of $X_i$ from both outputs uses only $Y_i$. Thus with
$$
C=(K^{-1}+H^TH)^{-1},\qquad G=CH^T=KH^TV^{-1},
$$
$G$ is diagonal. Hence $C_{12}=-t C_{11}=-s C_{22}$, so $0<st<1$ by positive definiteness. Negating user 2's input and output flips both gains and preserves the model, so take $s,t>0$. Since
$$
D=1+(1+t^2)P+(1+s^2)Q+2(s+t)c+d^2L,
$$
$c>0$ (moving right from a negative value improves both active candidates, and at zero only $D$ is active). Either $D=U_1U_2$ or $D'=0$, the latter giving $c_*=(s+t)/d^2$.

To solve both cases put $z=c/L$. Comparing entries of $C^{-1}=K^{-1}+H^TH$ using the two relations on $C_{12}$ gives
$$
Q/L=(td-z)/s,\qquad P/L=(sd-z)/t,\qquad
1/L=F(z)=(td-z)(sd-z)/(st)-z^2.
$$
On $0<z<d\min(s,t)$ with $F>0$, $F$ decreases strictly, so $c=z/F(z)$ increases strictly. Moreover
$$
\frac{U_1U_2}{D}=\frac{1-c^2/(PQ)}{1-C_{12}^2/(C_{11}C_{22})}
=\frac{1-c^2/(PQ)}{1-st},
$$
by taking the ratios of corresponding diagonal entries of $C^{-1},K^{-1}$ and their determinants. Thus in the first case $z^2=(td-z)(sd-z)$, giving $z_*=st d/(s+t)$. Since $F(z_*)=st d^3/(s+t)^2$, this also gives $c_*$ and is the unique solution in the second case. Substitution yields exactly the claimed powers.

**1. Achievability.** At these powers $c_*^2=stPQ$, and reversing the entry calculations gives $G=d\operatorname{diag}(P/U_1,Q/U_2)$ and $D=U_1U_2$. The determinant is maximal at $c_*$. Set $A=\operatorname{diag}(\sqrt{U_1},-\sqrt{U_2})$. Then $ACA^T=K$ because $C_{ii}=K_{ii}/U_i$ by inversion and the correlation changes sign. Use
$$
X_{j+1}=A(X_j-GY_j)
$$
with vector time index $j$. Both matrices are diagonal, so only local feedback is used. Initialize the two coordinates independently on centered equally spaced message grids in $[-\epsilon,\epsilon]$ with $\epsilon^2<\lambda_{\min}(K)$. The covariance update
$$
S\mapsto A[(I-GH)S(I-GH)^T+GG^T]A^T
$$
preserves order and fixes $K$ by the regression error identity. Thus all second moments stay within budget, including initialization. Receiver $i$ estimates its initial coordinate by the corresponding coordinate of $\sum_{j=1}^n A^{1-j}GY_j$. The error is $(A^{-n}X_{n+1})_i$, of second moment at most $K_{ii}U_i^{-n}$. Nearest-grid decoding therefore succeeds for every rate below $\tfrac12\log_2 U_i$ by Chebyshev. Take closure. Strict concavity of $D$ forces $c_*$ at optimality and the individual cuts then force both rates.

**2. Entropy power.** At time $j$ condition on $T=(M_2,Y_1^{j-1},Y_2^{j-1})$ and subtract known $X_2$ contributions. An orthogonal rotation gives $W=\sqrt{1+t^2}X_1+N$ and independent standard noise $N'$ with $Y_2-X_2=(tW+N')/\sqrt{1+t^2}$ (choose the sign of $N'$ accordingly). Put $J_j=h(W\mid T)-h(N)$. The joint-output Fano argument gives $R_1\le n^{-1}\sum J_j+o(1)$. By the scalar entropy power inequality at each history and convexity of $f_t$,
$$
h(Y_{2,j}\mid M_2,Y_2^{j-1})\ge h(Y_{2,j}\mid T)\ge h(N)+f_t(J_j).
$$
Sum and use Jensen again in the intended-output bound for user 2. This proves the inequality since $f_t$ is increasing. Also $x-f_t(x)$ increases, so replacing $R_1-f_t(R_1)$ in the sum bound by its value at $\tfrac12\log_2 U_1$ recovers exactly the first genie bound. Exchange users for the second.

For $P=Q=100,s=t=1/10$, $V_i\le122$. Averaging the inequalities and applying convexity gives $y(100+y)\le101\cdot122$ for $y=2^{R_1+R_2}$, violated at $72$. At $c=0$ the older bounds have $U_i=V_i=102$, genie products $102^2/2>72^2$ and $D=10004>72^2$, admitting equal rates with that sum.

## Verification

First attempt. The problem is open with `lean_status: pending` and no paired frozen statement. I used the written real channel with independent noises and strictly causal local feedback. No Lean verification or independent review. As a direct check at $(24,3,1,1/2)$, $c_*=6$, $G=\operatorname{diag}(3/4,3/8)$ and $A=\operatorname{diag}(4,-2)$ give the covariance fixed point and $D=64$. The proof excludes zero powers and zero cross gains from Claim 1. Opposite signs and $st=1$ fail positive definiteness of the required posterior. All reported comparisons are algebraic.

## Dead ends

At $P=Q=10,s=t=1$ diagonal regression would require a singular posterior. Thus even optimizing arbitrary input correlations cannot make the cut bound exact there. The symmetric positive-gain equality family reduces to $P=2/(1-s^2)^2$ for $s<1$, already in Kramer (2004). Neither argument determines the full region, the equal-SNR/INR example, or the general INR = SNR squared curve.

## References

- No prior files in `attempts/gaussian-ic-feedback-capacity/`. Related methods in `attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md` (linear modes) and `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md` (receiver enhancement).
- [Kramer, 2004 correction and capacity theorem](https://9p.io/who/gkr/Papers/ifnIT02_corr04.pdf), author copy, theorem and initialization. Checked the symmetric condition also against [Suh and Tse, 2011](https://web.stanford.edu/~dntse/papers/st11.pdf), pp. 2673 and 2679, Theorem 1 (7) and Theorem 3. The latter uses complex rates. The real converse above retains the signed covariance.
- [Wu, Vishwanath and Arapostathis](https://citeseerx.ist.psu.edu/document?doi=a611550739dad4bdf20d2bf694cc370bdfdaf006&repid=rep1&type=pdf), §V.B on decentralized linear strategies. [Truong and Yamamoto](https://arxiv.org/pdf/1807.10881), v2, Corollary 2 and (99)–(103) on symmetric recursions. [Sahai et al.](https://arxiv.org/pdf/1104.4805), v3, abstract and §V feedback architectures.
- Web searches included “Gaussian interference channel with feedback” with “exact”, “asymmetric”, “cut-set”, “LQG”, “entropy power inequality”, and 2025–2026 updates. I found no later matching asymmetric classification in the results checked. The extensions relative to the sources above are the unequal-gain equality family, necessity for the specified bound, and the explicit comparison in Claim 2. No priority claim.
