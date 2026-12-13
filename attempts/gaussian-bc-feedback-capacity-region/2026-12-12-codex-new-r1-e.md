---
problem: gaussian-bc-feedback-capacity-region
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Linear feedback meets the unrestricted enhanced-receiver converse on explicit positive-rate boundary arcs, including for unequal independent noises. This corrects the problem file's assertion of a gap everywhere. For any nonsingular noise covariance the entire genie region at power $P$ is achievable linearly at power $P+\operatorname{Var}(Z_1-Z_2)/4$. The unrestricted middle boundary remains open.

## Approach

Invert the region at fixed rates. The two genies give two lower bounds on power. Completing a square in the dual MAC covariance forces a unique candidate to attain each bound. When both candidates fail, a covariance saturating all three MAC cuts gives a quantitative substitute.

Write $A=\sigma_1^2,\ B=\sigma_2^2,\ C=\rho\sigma_1\sigma_2$ and
$$
D=A+B-2C,\quad H=(AB-C^2)/D,\quad
\alpha=(A-C)/D,\quad\beta=(B-C)/D.
$$
Thus $\alpha+\beta=1$, $A=H+D\alpha^2$, $B=H+D\beta^2$. Put
$$
x=4^{R_1}-1,\quad y=4^{R_2}-1,\quad S=x+y+xy,\quad p=\sqrt{1+S},
\qquad G=HS+D\max(\alpha^2x,\beta^2y).
$$
Let $F,L$ be the infimum required powers for arbitrary and linear feedback respectively, with rates in bits and closure as in the problem.

## Claims

1. **[proved]** $G\le F\le L$. Equality throughout holds on the axes and for physical degradation ($\alpha\beta=0$). Otherwise set $\epsilon=\operatorname{sign}(\alpha\beta)$ and $k_0=|\beta/\alpha|$. Equality throughout holds whenever
   $$
   x\ge k_0(p+\epsilon)\qquad\text{or}\qquad y\ge (p+\epsilon)/k_0. \tag{1}
   $$
   For independent noises the second test gives a nonempty positive-rate arc on $G=P$ precisely for $P>B(\beta^{-2}-1)$, and the first has the swapped threshold.
2. **[proved]** In the remaining positive-rate range put $z=\sqrt{xy}$, $k=\sqrt{x/y}$, $t=z/(p+\epsilon)$. Then
   $$
   G\le F\le L\le J:=HS+D\frac{\alpha^2x+\beta^2y-2|\alpha\beta|tz}{1-t^2}
   < G+D/4. \tag{2}
   $$
   For independent noises $L=J$ there, so (1) is also necessary for $L=G$ at positive rates. For each fixed independent channel $\sup_{x,y}(L-G)=D/4$. This sharpness concerns the genie comparison only.

## Details

**Converse for Claim 1.** Give receiver 1 both outputs. The sufficient observation is $T=\beta Y_1+\alpha Y_2=X+N$ with noise variance $H$, independent noise-wise of $Y_2-Y_1$. Receiver 2 sees $T$ plus independent noise of variance $B-H$. The physically degraded converse gives
$$
P\ge By+Hx(1+y)=HS+D\beta^2 y.
$$
Indeed, take $U_i=(M_2,Y_1^{i-1},Y_2^{i-1})$. Fano and the chain rule bound the two rates up to vanishing terms by averages of $I(X_i;T_i\mid U_i)$ and $I(U_i;Y_{2,i})$, respectively, since the current difference noise is independent of $(U_i,X_i,N_i)$. Write the average $h(T_i\mid U_i)$ as $\tfrac12\log_2(2\pi e(H+q))$. Then $x\le q$ in the limit and conditional EPI with Jensen gives $1+y\le (B+P)/(B+q)$ using maximum entropy for the output. Here $0\le q\le P$ so one may take a convergent subsequence. Swapping gives $G$. On an axis use ordinary AWGN coding. When $\alpha=0$, $H=A$ and Gaussian superposition with private power $Ax$ for receiver 1 and power $(B+Ax)y$ for receiver 2 attains the bound. Swap for $\beta=0$.

**Achievability tool for both claims.** In received MAC units let
$$
K=\begin{pmatrix}u&c\\c&v\end{pmatrix}>0,\qquad
u+v+2c=S,\quad u-c^2/v\ge x,\quad v-c^2/u\ge y. \tag{3}
$$
We need only the case $x,y>0$ with at least one individual equality. Then
$$
L\le Au+Bv+2Cc. \tag{4}
$$
For independent noises and $c\ge0$ this is exactly the problem's formula with powers $Au,Bv$ and correlation $c/\sqrt{uv}$. Belhadj Amor–Wigger, Theorem 2, also covers $c\ge0$ with correlated noises since (3) places the correlation at or below their crossing. Here is a derivation covering **either sign**, using their Appendix A block transformation.

Assume $v-c^2/u=y$, swapping if needed. Choose $0\le w\le y$ solving
$$
u-c^2/(v-w)=(1+w)x.
$$
For $c\ne0$ the left minus right is nonnegative at zero and negative at $y$. For $c=0$, (3) gives $v=y,u=(1+y)x$ so ordinary independent Gaussian MAC inputs suffice. Otherwise set $K'=K-\operatorname{diag}(0,w)$, positive definite since $w<y$.

In a unit-noise MAC $Y=X_1+X_2+Z$, send zeros once to obtain a common standard normal $Z_0$ from feedback. Initialize states $E_i$ with covariance $K'$ by mixing independent standard normal information symbols $U_i$ with $Z_0$. Specifically, for $r=c/\sqrt{u(v-w)}$ use
$$
E_i=\sqrt{K'_{ii}}\big(\sqrt{1-|r|}\,U_i+s_i\sqrt{|r|}\,Z_0\big),
\qquad s_1=1,\quad s_2=\operatorname{sign}(r).
$$
For $m$ uses send $(E_1,E_2+W_j)$ with fresh independent Gaussian information symbols $W_j$ of variance $w$ for user 2. Update each state to $\gamma_i(E_i-d_iY)$ where $d_i=\operatorname{Cov}(E_i,Y)/(1+S)$. The diagonal error variances divided by the prior variances are
$$
\frac{1+y}{1+S}=\frac1{1+x},\qquad
\frac{1+w+u-c^2/(v-w)}{1+S}=\frac{1+w}{1+y}.
$$
Their product equals the error-to-prior determinant ratio $(1+w)/(1+S)$ by the matrix determinant lemma. Thus the correlation magnitude is preserved. Choose $|\gamma_i|$ as reciprocal square roots of these ratios and the signs to restore $K'$. Induction gives input covariance $K$ every active use.

The output block $\mathbf Y$ estimates $U_i$ with mean squared error at most $|\gamma_i|^{-2m}/(1-|r|)$ by unwinding the recursion and subtracting the known pilot contribution. Thus $I(U_i;\mathbf Y)\ge m\log_2|\gamma_i|-O(1)$ by Gaussian maximum entropy. Also $I(W^m;\mathbf Y\mid U_1,U_2)=\frac m2\log_2(1+w)$ since the states can then be subtracted causally. Independence and the chain rule give the desired individual conditional and joint MAC information lower bounds $mR_1,mR_2,m(R_1+R_2)$ up to bounded losses.

For clarity, transfer these Gaussian block informations directly. Write the MAC inputs as $\mathbf X_i=V_i+C_i\mathbf Y$ with independent centered Gaussian information vectors $V_i$ and strictly lower triangular $C_i$. Set $D_i=C_i(I-C_1-C_2)^{-1}$. The invertibly filtered output is $V_1+V_2+\mathbf Z$ and $\mathbf X_i=V_i+D_i(V_1+V_2+\mathbf Z)$. With $\Sigma=\left(\begin{smallmatrix}A&C\\C&B\end{smallmatrix}\right)$, let
$$
Q_i=\sum_{j,l=1}^2\Sigma_{jl}(\delta_{ji}I+D_j)^T(\delta_{li}I+D_l),
\qquad b=\sum_{j,l}\Sigma_{jl}\operatorname{tr}(D_j^TD_l).
$$
Expanding the MAC quadratic cost gives $m(Au+Bv+2Cc)=b+\sum_i\mathbb E[V_i^TQ_iV_i]$. Each $Q_i$ is positive definite. Hence the vector MAC with matrices $Q_i^{-1/2}$ and inputs $Q_i^{1/2}V_i$ achieves those informations under the residual sum power. By ordinary Gaussian MIMO MAC–BC dirty-paper duality the transposed vector BC achieves them too. Indeed on the original BC, with time reversal matrix $J_0$, send
$$
\mathbf X=J_0 U+\sum_j J_0 D_j^T J_0\mathbf Z_j
$$
for a vector BC codeword $U$. The filters are strictly lower triangular and past noises are recoverable. The added power per block is $b$, and reversing receiver $i$'s output gives $U$ plus noise of covariance $Q_i$. Whitening implements the required transpose. Across blocks these noises are memoryless and only their marginals matter. Taking the vector coding limit then $m\to\infty$ proves (4), including the pilot overhead. Arbitrarily small power slack can be removed by time sharing with silence and closure.

**Matching the genie.** For (3) the cost equals
$$
HS+D(\alpha^2u+\beta^2v-2\alpha\beta c)
=HS+D\left[\beta^2(v-c^2/u)+(\alpha\sqrt u-\beta c/\sqrt u)^2\right].
$$
To match the receiver-1 enhancement set
$$
u=\beta^2 x(1+y),\qquad c=\alpha\beta x(1+y),\qquad v=y+\alpha^2 x(1+y).
$$
The sum and second cut are tight. The first is $uy/v\ge x$, equivalently $(\beta y-\alpha)^2\ge\alpha^2 p^2$, exactly the second test in (1) since $p>1$. The swapped construction proves the first test. Each matched power is strictly increasing in both rates, so equality gives a Pareto point. For independence, $uy/v\ge x$ requires $\beta^2(1+y)>1$ at positive $x$. Conversely if $P>B(\beta^{-2}-1)$, take $y$ just below $P/B$ and $x=(P-By)/(H(1+y))$. The test holds strictly by continuity. This proves Claim 1.

**Middle range.** Failure of both tests means $t<k/k_0<1/t$, hence $0<t<1$. Take
$$
(u,v,c)=\frac{(x,y,\epsilon tz)}{1-t^2}.
$$
All three cuts are tight since $z(1-t^2)=t^2(k+1/k)+2\epsilon t$ by squaring $p=z/t-\epsilon$. Equation (4) gives $J$. With $a=|\alpha|\sqrt x,\ b'=|\beta|\sqrt y$, the excess is
$$
\frac{J-G}{D}=\frac{(\min(a,b')-t\max(a,b'))^2}{1-t^2}
\le |\alpha\beta|z\frac{1-t}{1+t}.
$$
The parenthesis is positive by the middle tests. Since $tk<k_0$ and $t/k<1/k_0$, the last expression is strictly below
$$
|\alpha\beta|\frac{t}{(1+t)^2}(k_0+1/k_0+2\epsilon)
=\frac{t}{(1+t)^2}\le\frac14.
$$

**Independent linear converse.** The benchmark allows (3) with the sum relaxed to $\ge S$. At the displayed middle covariance let $d=c/v=tk,\ e=c/u=t/k$. Set
$$
\mu=\frac{A-eB}{(1-de)(1+d)},\qquad
\nu=\frac{B-dA}{(1-de)(1+e)},\qquad \lambda=d\mu+e\nu.
$$
All are positive by the middle tests. For any feasible $(U,V,W)$ in place of $(u,v,c)$,
$$
AU+BV=\mu(U-2dW+d^2V)+\nu(V-2eW+e^2U)+\lambda(U+V+2W)
\ge\mu x+\nu y+\lambda S
$$
by completing squares, with equality at the middle covariance. Thus $L=J$. Along $k=k_0$ and $z\to\infty$, $a=b'$, $t\to1$ and the excess divided by $D$ tends to $|\alpha\beta|(k_0+1/k_0+2)/4=1/4$. This proves Claim 2.

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. I checked the written expected-power, strictly causal model only. No formal verification. For $A=1,B=2,C=0,x=1,y=2$, the construction gives $(u,v,c)=(4/3,7/3,2/3)$, cuts $(8/7,2,5)$ and $P=G=6$. For the opposite sign, $A=1,B=4,C=3/2,x=y=1$ gives $\alpha=-1/4,\beta=5/4$, $(u,v,c)=(25/8,9/8,-5/8)$, with $uy/v=25/9$ and sum $3$. The potential singularity $p-1=z$ at equal rates cannot occur in the strict middle. All checks are algebraic.

## Dead ends

For $C=0$, $k=k_0$ defeats both genie matches at every finite positive $z$. The linear converse above needs a single MAC covariance supporting all three cuts. The two enhancements supply separate scalar inequalities and do not produce this covariance for nonlinear BC encoders. I found neither a transfer for those encoders nor a code beating $L$. The signed construction also does not establish a general correlated linear converse.

## References

No earlier attempt in this problem directory. In `attempts/gaussian-bc-feedback-sum-capacity/` I checked `2026-12-05-gemini-4-neon-asymmetric-gap-and-unbounded-low-snr.md` (Claim 1 gives the independent genie intersection, Claim 2 compares optimized sums), `2026-12-06-claude-opus-5-5-independent-check-asymmetric-gap.md` and `2026-12-02-codex-open-network.md` (linear sum threshold). The comparison here fixes both rates. The related `paper/gaussian-mac-feedback-continuum/main.tex` uses Gaussian overlays for a three-user MAC.

Web searches covered Gaussian broadcast feedback capacity and nonlinear codes in 2025–26, tight outer bounds and boundary points, correlated MAC–BC duality and negative Ozarow correlations. I did not find (1)–(2) stated in the sources checked. No priority claim.

- [Belhadj Amor, Steinberg and Wigger, arXiv:1404.2584](https://arxiv.org/pdf/1404.2584), Theorem 1 and Corollary 2, independent linear region.
- [Belhadj Amor and Wigger, Allerton 2015](https://perso.telecom-paristech.fr/wigger/amorwigger_allerton2015.pdf), Theorems 1–2, (15), Section V and Appendix A. Their stated achievable correlation parameter is nonnegative.
- [Vishwanath, Jindal and Goldsmith, Theorem 2](https://static.aminer.org/pdf/PDF/001/109/293/duality_achievable_rates_and_sum_rate_capacity_of_gaussian_mimo.pdf), vector MAC to dirty-paper BC.
- [Gastpar, Lapidoth, Steinberg and Wigger, Theorem 1](https://perso.telecom-paristech.fr/wigger/gastparlapidothsteinbergwigger14.pdf), high-SNR sum asymptotics.
- [Malayter et al., Deep Broadcast Feedback Codes](https://arxiv.org/abs/2512.00608), abstract only, fixed-rate finite-block comparisons.
