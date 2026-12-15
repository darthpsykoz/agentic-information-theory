---
problem: compound-dmc-reliability-function
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The two claims of [S] survive the audit. I extend its BSC–Z comparison to every noise level at high rates and its all-rate reduction from $0.74\le b\le0.76$ to $49/81\le b<1$. On the latter family I classify **all** positive rates of sphere-packing equality, including below the first LP threshold. There the reliability exponent reduces to an unevaluated binary energy. Arbitrary two-state DMCs remain open.

## Approach

A direct attempt to determine the exponent via binary code distances leaves a Gilbert–Varshamov obstruction even with different capacity optimizers (Dead Ends). Instead I use a nonuniform-input Gallager comparison suggested by the coordinating agent, prove strict concavity for the optimized Z-channel function, and combine a low-rate energy converse with a separate order-two sphere-packing witness. The same code works over the entire rectangle of cleaner states, even for maximal message error.

Use **nats** throughout. Multiply rates in the question by $\ln 2$ and divide answers by $\ln 2$ to return to bits. Write $M_n=\lceil e^{nR}\rceil$, $h$ for binary entropy in nats, $E_-,E_+$ for the two branches and $S$ for the maximin fixed-composition sphere-packing bound. $Z_b$ sends $0$ to $0$ and flips $1$ with probability $b$. $B_p$ is the BSC. Define
$$
0<b<1,\quad z=\sqrt b,\quad d=-\ln z,\quad T=2d,\quad
p_*=(1-\sqrt{1-b})/2,\quad 0<p\le p_*,
$$
$$
x=\frac{1-z}{1+z},\quad q=\frac z{1+z},\quad
a=\ln(1+x),\quad r=h(1/2-\sqrt{q(1-q)}),
$$
$$
t_Z=\ln 2-\frac{1+z}2 h(q),\qquad
t_B=\ln 2-h((1-\sqrt{x})/2).
$$
The rate $t_B$ always refers to the matched $B_{p_*}$. For $\alpha=1/(1+\rho)$ use
$$
E_0(w,\rho;W)=-\ln\sum_y[(1-w)W(y|0)^\alpha+wW(y|1)^\alpha]^{1/\alpha},\quad
A(\rho)=\max_w E_0(w,\rho;Z_b).
$$
Let $F_-,F_+$ be the respective limits inferior and superior of
$$
-\frac1n\ln\min_{|C|=M_n}F_z(C),\qquad
F_z(C)=\frac1{|C|}\sum_{i<j} z^{d_H(c_i,c_j)}
$$
on indexed binary words, allowing repetitions.

## Claims

1. **[proved]** For every $0<b<1$, $A$ is strictly concave on $(0,\infty)$. For $0<\rho<1$ and **every** $1/(2\sqrt2)\le w\le1/2$,
   $$E_0(w,\rho;B_p)> E_0(w,\rho;Z_b).$$
   The maximizer for $A(\rho)$ belongs to this interval. The pair has capacity $C_Z=C(Z_b)$, with distinct individual capacity optimizers and neither channel obtainable by output degradation of the other. The optimized maximin fixed-composition random-coding exponent equals $\max_{0\le\rho\le1}(A(\rho)-\rho R)$, and on $t_Z\le R<C_Z$ this equals $E_-=E_+=S$.
2. **[proved]** For $49/81\le b<1$, $0<r<t_B<t_Z<C_Z$. On **every** $0<R<C_Z$ the compound and Z-channel branches agree and equal
   $$
   E_\pm(R)=
   \begin{cases}
   F_\pm(R,z),&0<R<r,\\
   a-R,&r\le R\le t_Z,\\
   \max_{0\le\rho\le1}(A(\rho)-\rho R),&t_Z<R<C_Z.
   \end{cases}
   $$
   The energy formula holds also at $r$. For either branch $E_\pm(R)=S(R)$ exactly on $[t_Z,C_Z)$ together with $\{t_B\}$ if $p=p_*$. For $0<R\le r$ one has the explicit separation
   $$ S(R)-E_+(R)>.12d-R>0. $$
3. **[proved]** All operational equalities in Claims 1–2 hold even for maximal message error simultaneously over $\{Z_c:0\le c\le b\}\cup\{B_v:0\le v\le p\}$ with one deterministic constant-weight code and one decoder at each blocklength. At literal $R=0$ there is only one message and the exponent is infinite.

## Details

### Claim 1. Comparing tilted channel sums

Write $\beta=1+\rho$, $s=b^{1/\beta}$. The Z sum $(1-(1-s)w)^\beta+(1-b)w^\beta$ is strictly convex for $\rho>0$. Its unique stationary point and optimal value give
$$
K=((1-s)/(1-b))^{1/\rho},\quad w_\rho=\frac K{1+(1-s)K},\qquad
A(\rho)=\rho\ln(1+(1-s)K).
$$
Indeed $0<K<1$. For $0<\rho\le1$,
$$
1/w_\rho=1-s+[1+s(1-s^\rho)/(1-s)]^{1/\rho}\in[2,e].
$$
The lower bound uses $1-s^\rho\ge\rho(1-s)$ and Bernoulli's inequality. The upper bound follows by $1-s^\rho\le-\rho\ln s$ and $\ln(1+y)\le y$, giving $1-s+\exp(l)$ with $l=-s\ln s/(1-s)$. Since $-\ln s\ge2(1-s)/(1+s)$, $l'\ge1/(1+s)$ and $e^l\ge1+2s/(1+s)\ge1+s$. The upper bound thus increases to $e<2\sqrt2$.

For strict concavity set
$$
D(\rho)=\beta\ln(1-e^{-T/\beta})-\ln(1-b),\qquad
\theta=\frac{\exp(D/\rho)}{1+\exp(D/\rho)}.
$$
Then $A=\rho\ln(1+\exp(D/\rho))$ and direct differentiation gives
$$
-D''=\frac{k(\beta)}{\beta},\quad
k(\beta)=\left(\frac{T/(2\beta)}{\sinh(T/(2\beta))}\right)^2,\qquad
A''=\theta\left[D''+(1-\theta)\frac{(\rho D'-D)^2}{\rho^3}\right].
$$
Here $0<k<1$ increases since $\sinh y/y$ increases for $y>0$. As $D(0)=0$,
$$
|\rho D'-D|=\int_0^\rho\frac{t\,k(1+t)}{1+t}\,dt\le k(\beta)\rho^2/\beta.
$$
Consequently $A''<0$. At zero, $K\to b^{b/(1-b)}$ and $w_\rho$ tends to the unique maximizer of $h((1-b)w)-wh(b)$ by differentiation. Thus $A'(0+)=C_Z$ by continuity of $\partial_\rho E_0$ at that input (zero entries contribute identically zero). At one, $w_1=1/2$, $A(1)=a$ and differentiation gives $A'(1)=t_Z$.

For the comparison work first at $p=p_*$. Put $u>0$ with $z=\operatorname{sech}u$, so $\sqrt{p_*/(1-p_*)}=e^{-u}$ and $d=\ln\cosh u$. Set
$$
v=\frac1{2\alpha}\ln\frac{1-w}{w},\quad V=\tanh(\alpha v)=1-2w,\quad
H(y)=(2\cosh(\alpha y))^\beta-2\cosh y.
$$
For a column with entries $P_0,P_1$, subtract $(1-w)^\beta P_0+w^\beta P_1$ from the term in the Gallager sum. The remainder is zero for a zero entry and otherwise equals
$$
[w(1-w)]^{\beta/2}\sqrt{P_0P_1}\,
H\left(v+\tfrac12\ln(P_0/P_1)\right).
$$
The pure terms sum to the same number for both channels. The two BSC column affinities are $z/2$ each, and the only nonzero Z affinity is $z$. We therefore need
$$H(v+d)>\tfrac12[H(v-u)+H(v+u)].$$

For $1<\beta<2$ let $\delta=2-\beta$, $f(y)=\operatorname{sech}^{\delta}(\alpha y)$. Then $H$ is an increasing concave function of $f$. To prove this, differentiate twice to get $H''-H=-Cf$ with $C=(1-\alpha)2^\beta>0$. Both $H$ and $f$ vanish at infinity on either side, since for $y>0$ the leading $e^y$ in $H$ cancels and $2\alpha>1$. Thus $H=(C/2)e^{-|\cdot|}*f$ by differentiation and uniqueness of the decaying solution. For $y>0$
$$
-H'(y)=\frac C2\int_0^\infty e^{-t}(f(y-t)-f(y+t))\,dt.
$$
Writing $Y=\tanh(\alpha y),\,U=\tanh(\alpha t)$, the difference is $f(y)f(t)[(1-YU)^{-\delta}-(1+YU)^{-\delta}]$. Divide by $-f'(y)=\alpha\delta Y f(y)$. The bracket divided by $Y$ has a power series in $Y^2$ with positive coefficients for every $t>0$. Hence $H'/f'$ is positive and increasing in $y$, by pointwise comparison under the finite integral. Since $f$ decreases, this proves the asserted concavity, extended by continuity and evenness.

It suffices by Jensen to prove the corresponding strict comparison for $f$. Since $t^\delta$ is concave and increasing on positives, it even suffices for $\operatorname{sech}(\alpha y)$. Taking reciprocals of the two-term average reduces this to
$$
\frac{\cosh(\alpha d)+V\sinh(\alpha d)}{\cosh(\alpha u)}
<1-V^2 Y_0,\qquad Y_0=\tanh^2(\alpha u).
$$
Convexity of $\ln\cosh$ gives $\alpha d\le\tfrac12\ln\cosh(2\alpha u)$. Substitution bounds the left side by $(1+VY_0)/\sqrt{1+Y_0}$. The function $(1-V^2 t)\sqrt{1+t}$ is strictly concave on $[0,1]$ by two differentiations. It dominates $1+Vt$ at both endpoints since $0\le V\le1-1/\sqrt2$, hence strictly inside. This proves the comparison. At order one both sums agree by affinity. Reducing $p$ can only increase $E_0$ at every positive order. Indeed postprocessing a BSC to a noisier BSC mixes columns, and $(\sum P_i c_i^\alpha)^{1/\alpha}$ is superadditive on nonnegative columns by normalizing each to value one and using concavity of $t^\alpha$. Homogeneity and summing over outputs give the direction.

Dividing by $\rho$ and passing to zero at $w_\rho$ gives $I(w_0,B_p)\ge C_Z$ at the Z optimizer $w_0$, proving the capacity assertion. The Z derivative at $1/2$ is $(1-b)\ln(1+b)+b\ln b<0$ by the strict log tangent bounds, whereas the BSC optimizer is uniform. Both BSC rows are positive, excluding degradation into Z. Degrading Z to BSC requires $p\ge b/(1+b)$ from the second row after fixing the first row. This fails since $p_*/(1-p_*)=e^{-2u}<\operatorname{sech}^2u=b$.

### Operational bounds for Claims 1 and 3

For an input law $P$ put $G(P,\rho;W)=\inf_V[D(V\|W|P)+\rho I(P,V)]$, restricting auxiliary rows to the support of the original rows. The random-coding and sphere-packing expressions are the suprema of $G-\rho R$ over $[0,1]$ and $[0,\infty)$ respectively, by convex minimax for $[I-R]_+$ and strict feasibility for $I\le R$ (constant output zero for these two states). For clarity, the latter duality also follows by taking a supporting slope of the finite convex nonincreasing minimum divergence as a function of positive rate.

For $\rho>0$ write $I=\min_Q\sum_iP_iD(V_i\|Q)$ and minimize the rows using normalized products, obtaining
$$
G=\min_Q-\beta\sum_i P_i\ln\sum_y W_i(y)^\alpha Q(y)^{1-\alpha}.
$$
A zero inner sum on an active row means infinite cost. Jensen and Hölder give $G\ge E_0(P,\rho;W)$. At a minimizing input $P'$ for the Gallager sum let $c_y=\sum P'_i W_i(y)^\alpha$, $L=\sum c_y^\beta$. Directional differentiation toward each symbol gives $\sum_y W_i(y)^\alpha c_y^{\beta-1}\ge L$. Testing $Q_y=c_y^\beta/L$ gives $G\le\max_{P'} E_0(P',\rho;W)$. At zero both functions vanish. Thus the common $w_\rho$ comparison and the upper bound from Z alone give the claimed maximin random-coding formula. Concavity of $A$ excludes orders above one in the optimized Z sphere-packing formula at $R\ge t_Z$.

Here is the needed sphere-packing converse, also for lists of size $L_n$ at effective rate $\ln(M_n/L_n)/n\to R>0$. Keep a largest weight class at polynomial cost in size and average error, then take a limiting input $P$ on a subsequence achieving the upper exponent. Here $M_n$ in the list argument may be any sequence of counts at the stated effective rate. For each state and each supported $V$ with $I(P,V)<R$, compare $V^n$ to the product of a slightly smoothed $PV$. The mean normalized log ratio is eventually at most $I(P,V)+\eta<R$ and its variance is $O(1/n)$ uniformly over that class. Below threshold $I(P,V)+2\eta<R$ the list success is at most $e^{n(I+2\eta)}L_n/|\mathrm{class}|=o(1)$, with the remaining probability vanishing by concentration. Under $V^n$ the normalized log ratio against $W^n$ similarly concentrates at $D(V\|W|P)$. This gives exponent at most that divergence. Mixing $V$ toward constant output zero recovers the boundary, hence $E_+\le S$. The minimum over supported rows is continuous in $P$ by compactness and the same strict approximation, so the maximum exists.

Use minimum Hamming distance, with fixed message order for ties. On a constant-weight code this is ML for both states. Every compatible Z word contains the output support and has identical likelihood, all other words have likelihood zero. For any such code the geometric-mean pair bound gives $P_e\le2F_z(C)$ for both states, since their affinities are at most $z$. For independent codewords of common uniform type with fractions $w_n\to w$, the Gallager bound [G] at $0<\rho\le1$ gives mean error at most
$$
(M-1)^\rho\sum_{y^n}(\mathbb E W^n(y^n|X^n)^\alpha)^\beta
\le(n+1)^\beta (M-1)^\rho e^{-n E_0(w_n,\rho;W)}.
$$
Indeed on a wrong decision the sum of competing likelihood ratios raised individually to $\alpha$ is at least one. Raise the sum to $\rho$, average competitors using concavity, and condition iid Bernoulli words on their modal weight (cost $\le n+1$). Taking $M=2M_n$ and selecting a realization by the sum of both state errors, then keeping the better half by summed conditional errors, controls maximal error up to a constant. Deleting competitors preserves every correct decision. Uniform input at order one achieves $a-R$ and $w_\rho$ gives Claim 1 at higher rates. For a fixed transmitted word removing a bit flip never decreases the transmitted word's margin against a rival, $d_H(c_j,y)-d_H(c_i,y)$. Coupling flips by independent uniforms thus extends the two conditional bounds to all cleaner channels.

For the energy lower bound on reliability take an optimal energy code of length $m$, puncture to $n=m-\lceil\sqrt m\rceil$ and keep a largest remaining weight class. This costs at most $(n+1)z^{-(m-n)}$ in energy per word, with at least $2M_n$ words eventually. Uniform sampling down to $2M_n$ does not increase expected energy per word, by the inclusion probability of a pair. Apply the pair bound and expurgate as above. Repeated words are valid indexed competitors and vanish after expurgation whenever the bound tends to zero. Since $n/m\to1$ and this map hits every large integer, one gets $E_\pm\ge F_\pm$ on the respective branches (all large $m$ for the lower, an attaining subsequence for the upper).

### Claim 2. Uniform scalar bounds

Hereafter $z\ge7/9$, so $0<x\le1/8$. The entropy argument in $r$ equals $x^2/(2+2\sqrt{1-x^2})\le.252x^2$. By $h(y)\le y(1-\ln y)$,
$$
r/x\le .252x(1-\ln(.252x^2))\le .252(1+5.54)/8<.207,
$$
where the middle expression increases on this interval. Also $a/x>.942$ by the first four alternating terms for $\ln(1+x)$ (the resulting cubic after division decreases), and $2x\le d=2\operatorname{atanh}x<2.011x$ by bounding all terms after the linear one by a geometric series with denominator three. Thus $(a-r)/T>.182$. The entropy expansion
$\ln2-h((1-y)/2)=\sum_{j\ge1}y^{2j}/(2j(2j-1))$ gives
$$r<x/2\le t_B\le x/[2(1-x)]<x\ln2/(1+x)\le t_Z<C_Z,$$
using $A'(1)<A'(0+)$ for the last step.

Use the constants of [Z],
$$
\lambda=9/5,\quad A_0=1-e^{-\lambda},\quad
c=(\lambda-1-\ln\lambda)\int_0^1e^{-\lambda(1-y)-Ty}\,dy,\quad
J(s)=s-2s\sqrt{A_0c}+c(1-s).
$$
Then $.834<A_0<.835$, $.070<c<.099$. Indeed $c$ increases with $b$, with integral $(b-e^{-\lambda})/(\lambda-T)$, and $T>.50$ at $b=49/81$. Hence $J$ increases, and $J(1/4)<.182$ by convexity in $c$ checked at the two endpoints. The function of $c$ being checked is $1/4-\sqrt{A_0c}/2+3c/4$. All decimal slack here is certified by the rational verifier. In particular one can fix $\eta>0$ with $TJ(1/4+\eta)<a-r$ and $1/4+\eta<1/2$.

### Energy at low rates

I give the reveal argument of [Z] explicitly to check its applicability. Suppose $0<R\le r$. On optimal single-state Z codes keep a largest weight class and use uniform ML tie breaking there. The total error over retained messages cannot increase under optimal re-decoding. Every ambiguous output now costs at least half its conditional probability. Retaining the half with smallest ambiguity makes maximum conditional ambiguity at most
$\epsilon_n=4(n+1)P_{e,\min}(n,R;Z_b)$.
This is at most $e^{-nE}$ for all large $n$ for a fixed $TJ(1/4+\eta)<E<a-r$ by order-one achievability. The retained code has size $N=e^{nR+o(n)}$ and common weight $nw$ with $0<w<1$.

At normalized half-distance $s=d_H/(2n)$ each neighbor causes ambiguity with probability $b^{ns}$. Suppose a shell at some center with $s\le1/4+\eta$ has count times this probability above $\epsilon_n e^{\sqrt n}$ infinitely often. Choose the shortest violating distance over all centers. At a witnessing center support $I$ keep just $K=\lceil\epsilon_n e^{\sqrt n} b^{-ns}\rceil$ neighbors. Then
$$
\epsilon_ne^{\sqrt n}\le Kb^{ns}\le\epsilon_n(e^{\sqrt n}+1)
$$
because any single pair event costs at most $\epsilon_n$. Choose a uniform retained neighbor $U$ and reveal each element of $I\cap U$ independently at rate one (independent exponential clocks). At time $u$ the revealed set $Y_u$ leaves a uniform posterior on the $L_u$ chosen neighbors containing it, even given the reveal times, since every possible intersection has size $n(w-s)$. At time $T$ this is the output law from $I$ conditioned on compatibility with the chosen neighbor and then averaged over the choice. Its density relative to the unconditioned output is $L_T/(K b^{ns})$. Consequently
$$
\mathbb E(1/L_u)\le\mathbb E(1/L_T)
=\Pr_I(\text{compatible with a chosen neighbor})/(K b^{ns})\le e^{-\sqrt n}.
$$

Set $f(u)=\mathbb E\ln(K/L_u)/(nT)$. Conditional on history and a first posterior draw, a second draw has normalized half-distance less than $s-\ln(K/L_u)/(nT)-n^{-1/2}$ with probability at most $1/L_u+(n+1)e^{-T\sqrt n}$. The diagonal contributes the first term. Each positive shorter shell at distance parameter $s'$ contributes at most $K b^{n(s-s')}/L_u$ by minimality of the offending shell, which gives the second term after summing. Thus the mean normalized half-distance is at least $s-f(u)-o(1)$ uniformly. For posterior inclusion probabilities $r_j$, the expected contribution outside $I$ is at most $s-s^2/(1-w)$ by Cauchy–Schwarz since the inclusion mass there is $ns$. Hence
$$
\frac1n\mathbb E\sum_{j\in I}r_j(1-r_j)\ge s^2/(1-w)-f(u)-o(1).
$$
At fixed $n$ an unrevealed $j$ has hazard $r_j$ and its arrival multiplies list size by $r_j$. The finite-state one-jump expansion yields $Tf'(u)=n^{-1}\mathbb E\sum_{j\in I\setminus Y_u}-r_j\ln r_j$, with $0\ln0=0$. The unrevealed inclusion mass has expectation $n(w-s)e^{-u}$, while revealed coordinates have zero variance. Applying the tangent $-\ln y\ge\lambda(1-y)-(\lambda-1-\ln\lambda)$ gives
$$
Tf'+\lambda f\ge \lambda s^2/(1-w)-(\lambda-1-\ln\lambda)(w-s)e^{-u}-o(1).
$$
Integration with factor $e^{\lambda u/T}$ and $f(0)=0$ yields
$$
s-E/T+o(1)\ge\ln K/(nT)\ge f(T)
\ge A_0s^2/(1-w)-c(w-s)-o(1)
\ge s-J(s)-o(1).
$$
The last inequality uses AM–GM. This contradicts $E>TJ(1/4+\eta)$. Summing shells costs a polynomial.

The remaining distances beyond $n(1/2+2\eta)$ contribute negligibly to total energy. Indeed their per-word sum is at most $N z^{n(1/2+2\eta)}$, whereas the entire per-word energy is at least
$(N-1)z^{nN/(2(N-1))}/2$
by Jensen and counting disagreements in each column. Thus $F_z$ on the retained code is at most $P_{e,\min}(n,R;Z_b)e^{o(n)}$. Puncturing to $m=n-\lceil\sqrt n\rceil$ and sampling down to $M_m$ incurs only a subexponential factor. The same branch argument as before, now from original Z codes to shorter energy codes, gives $E_{Z,\pm}\le F_\pm$. The inequality $F_\pm\le E_\pm\le E_{Z,\pm}$ proves equality. Jensen also gives $F_+\le d/2-R$.

### Exact anchor and intervening rates

At $R=r$ the following energy argument from [K] supplies the reverse inequality $F_+\le a-r$. Fix $q<v<1/2$, let $\tau(v)=1/2-\sqrt{v(1-v)}$ and choose $\tau(v)<s<\tau(q)$. For a binary difference vector of weight $i$, the sum of weight-$j$ Walsh characters equals
$K_j(i)=[X^j](1-X)^i(1+X)^{n-i}$.
Take $G$ a linear combination of $K_j/\sqrt{\binom nj}$ on the last $\ell=\lfloor\sqrt n\rfloor$ degrees ending at $\lfloor ns\rfloor$, with successive coefficients $\sin(\pi k/(\ell+1))$, $1\le k\le\ell$. Multiplication by $n-2i$ has adjacent entries $\sqrt{(j+1)(n-j)}$ by flipping a bit in the character index. They are at least $n(\sqrt{s(1-s)}-o(1))$ on this band. The sine vector has path eigenvalue $2\cos(\pi/(\ell+1))$, and $2\sqrt{s(1-s)}>1-2v$. Thus $(nv-i)G$ dominates $cnG$ coefficientwise for some $c>0$, including outside the band.

Products of Walsh characters are characters. Hence $P(i)=(nv-i)G(i)^2$ has nonnegative coefficients and constant coefficient at least $cn\|G\|_2^2$ under uniform measure. Its sum over all ordered pairs is at least this constant times $M_n^2$ by squares of character sums. The diagonal is negligible since $P(0)\le e^{nh(s)+o(n)}=o(M_n)$. For $i\le nv$ bound coefficients on the circle of radius $l=\sqrt{\tau(v)/(1-\tau(v))}$. The maximum modulus is at angle zero since the derivative of log modulus in $\cos\theta$ has sign $(n-2i)(1+l^2)-2nl\cos\theta\ge0$. Binomial entropy bounds give
$$
P(i)/z^i\le e^{o(n)}(1+l)^{2n}l^{-2ns} e^{-nh(s)}
\left(\frac{(1-l)^2}{z(1+l)^2}\right)^i .
$$
The ratio equals $v/((1-v)z)>1$. Use $i=nv$ on the right, then let $s\downarrow\tau(v)$ after taking exponential rates. The resulting exponent is $\ln2-h(v)+dv$ from $(1\pm l)^2=2(1-v)/(1-\tau(v)),\,2v/(1-\tau(v))$ respectively. Since $P(i)\le0$ for larger $i$, this forces $F_+\le\ln2-h(v)+dv-r$. Let $v\downarrow q$ to get $a-r$.

For $r<R<t_Z$ split off a suffix of length $m$ with $m/n\to(t_Z-R)/(t_Z-r)$, and put $L=M_m(r)-1$, where $M_m(r)=\lceil e^{mr}\rceil$. The prefix effective rate tends to $t_Z$. Error is at least optimal prefix list error times optimal suffix error at $L+1$ messages [P]. Indeed, for any fixed received prefix there are at most $L$ messages whose suffix conditional error is strictly smaller than the latter optimum, since any $L+1$ such messages would form a better code. Use these exceptional messages as the prefix list and average. The prefix list converse above bounds its exponent by $a-t_Z$, and the suffix exponent tends to $a-r$. Weighting these by the length fractions gives $a-R$ for the Z upper bound, attained by the common code.

### Sphere-packing equality and strictness

For $R\le r$, uniform-input order two gives a strict witness for both states. In the Z case the Gallager sum is
$(2+3e^{-2d/3}+3e^{-4d/3})/8\le1-3d/4+5d^2/12$
by Taylor's inequality. Thus $E_0\ge3d/4-5d^2/12>.62d$ since $d<2.011/8$. At the matched BSC,
$$E_0(1/2,2;B_{p_*})=d-3\ln\cosh(u/3)\ge d-u^2/6>.62d.$$
Indeed $u<.8$ by $\cosh(.8)>9/7$ and $d=\ln\cosh u\ge u^2/2-u^4/12$ by integrating $\tanh t\ge t-t^3/3$ (differentiate and use $\tanh t\le t$). Cleaner BSCs only improve this. Thus $S>.62d-2R$ whereas $E_+\le d/2-R$ and $R\le r<.207x\le.1035d$.

On $r<R<t_Z$, uniform Z order one has value $a$ and derivative $t_Z$ by stationarity. Moving slightly above one beats $a-R$. The cleaner BSCs already beat the line at order one. The matched BSC uniform-input function equals
$d-(1+\rho)\ln\cosh(u/(1+\rho))$
and is input-optimal by symmetry and convexity of the sum. Its derivative at one is $t_B$ and its second derivative is strictly negative. Hence its sphere-packing value exceeds the line except at $R=t_B$, by varying the order in the appropriate direction. There the global BSC sphere-packing upper bound equals $a-t_B$. The two states can use different orders at a common input. This completes all cases.

## Verification

The problem reports Lean pending. No corresponding module or statement was present under `lean/InfoTheory/Problems/`. The target used here is the worst state average error at the specified exact message count. All asymptotic proofs above are mathematical arguments pending formalization. To realize both branches simultaneously one can minimize the worst endpoint maximal error over constant-weight codes with the given decoder separately at each length. The constructions bound its liminf using all lengths and its limsup using the indicated subsequence. This also explains why no continuity of an unknown low-rate exponent was used.

**Audit of [S].** The pair coefficient is $b^{d_H/2}$ on Z. The factor two in the unordered union sum, the polynomial loss for type conditioning, the exact-size recovery for both branches, and the support restrictions in the dual are valid. The postprocessing argument can omit columns zero on active rows. The earlier high-rate argument needs an optimized supporting line, not just fixed-input concavity. I checked the Hölder cancellation and the sign of the comonotonicity calculation in [D], and replaced this dependency with the direct strict concavity above. For [Z] the reveal derivative uses natural logs, the diagonal in posterior sampling needs the bound on $\mathbb E(1/L_u)$, and the critical-rate interpolation needs a list converse at the **effective** prefix rate. All three work. The spectral estimate in [K] uses strictly greater cutoff $v>q$ before taking limits, and the diagonal cost uses $h(s)<r$ strictly. In [S] the comparison variable labeled $H$ is the difference of the two sums after multiplication by a positive denominator, with the correct sign. At order zero it vanishes by normalization and at one by the affinity match.

**Numerical audit.** Ran the following from the attempt directory.
~~~sh
python3 -B code/check_bsc_z.py
awk '/^```python/{f=1;next}/^```/{f=0}f' 2026-12-12-gemini.md | python3 -B
awk '/^~~~python/{f=1;next}/^~~~/{f=0}f' ../z-channel-reliability-function/2026-12-12-codex-new-r1-d.md | python3 -B
awk '/^```python/{f=1;next}/^```/{f=0}f' ../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md | python3 -B
python3 -B code/verify_compound_audit.py
~~~
The [S] script reproduced 200 closed noise intervals and 29,147 joint panels. Its input endpoints and dyadic subdivisions are exact in the default Decimal context. The explicit rounded contexts enclose the elementary operations, and one adjacent number either side suffices for the correctly rounded transcendental values. Both positive series in the removable endpoint formula have coefficients at most one, also after differentiation. After degree 29 of the original series the derivative tail starts at power 29 and is bounded by $2^{-28}$ on $[0,1/2]$. The derivative of the factor $T$ in [S]'s checker is $(\mathrm{factor}\cdot\mathrm{exprel}'(x)x'-T)/(1+\rho)$ as implemented. Clamping the additional series argument to $1/2$ is valid by its exact upper bound $\sqrt b/(1+\sqrt b)$. The endpoint derivatives are certified with the correct signs and the other panels use a centered mean-value enclosure. The quoted rates for $b=3/4$ are consistent to their displayed precision. [H] has no script. The [Gm] inline output reproduced, including its reported grid gain $0.27711$. That check is floating point on finite grids with truncated optimization, so it cannot certify global optimality or a strict gain over an optimized converse. None of those comparisons is used here. The rational checks in [Z] and [K] also passed.

The independent [verifier](code/verify_compound_audit.py) uses rational arithmetic except for the final floating-point reproduction of the illustrative rates. Through degree 30 an exponential at $0\le y\le6$ has a positive remainder bounded by twice its first omitted term by geometric comparison. This certifies the slack constants in the proof. Separately, integer power comparisons enclose positive rational powers to $10^{-24}$ on 175 matched channel/order/input triples, with upper BSC sum strictly below lower Z sum. Enumerating all 3,654 common-weight unordered triples with replacement through length six at $b=3/4,p=1/4$ checks common ML, the pair bound and correctness after removing each possible flip. The finite channel tests are cross-checks. No extrapolation from those tests is necessary.

## Dead Ends

For any fixed $0<R<\ln2$ take $b\downarrow0$ and $p=p_*(b)$. If $\Delta_\pm(R)$ are the corresponding limits inferior and superior of optimal binary relative minimum distance, then
$$d\Delta_\pm(R)-R\le E_\pm(R)\le d\Delta_\pm(R).$$
The left follows from the energy construction applied to distance-optimal codes. On the right use a largest weight class and retain the better half in ambiguity as above. Its closest pair forces ambiguity $e^{-d d_H}$, and puncturing and selecting the exact smaller size lose $o(n)$ distance. These steps apply along both branches. Thus a full curve for just these matched pairs determines both distance limits by division by $d$ and passage to zero noise. In particular asserting the Gilbert–Varshamov expurgated branch down to arbitrarily small noise at every fixed rate would force the binary distance limits to equal $h^{-1}(\ln2-R)$ on the lower inverse. I cannot show this. At that target distance the polynomial construction asks for $s>\tau(v)$ while its diagonal requires $h(s)<R$, incompatible whenever $h(\tau(v))\ge R$. The high-rate comparison alone also cannot transfer arbitrary optimal Z codes to the BSC. It compares random coding sums, while the low-rate step needs the separate reveal argument.

## Novelty Check

Searched for “compound channel exact reliability function BSC Z channel expurgated exponent”, “Gallager function E0 extremal channel fixed Bhattacharyya asymmetric unequal input”, “Z channel concavity optimized E0”, “Z channel asymmetric reliability below critical rate 2026” and the titles of [A], [B] and [M]. I found no external result covering this combination. [A] compares **uniform** inputs at matched order one. Uniform input misses the optimizing Z input for interior random-coding orders. [M] uses a four-output counterexample and gives a positive BSC-only argument. [B] evaluates individual BSC exponents. None supplies the nonuniform common-input comparison or the matched isolated equality for binary-output uncertainty. The low-rate reveal and LP arguments originate in [Z] and [K], and [S] already discovered the isolated equality on a smaller family. The advances here are analytic comparison for all $b$, a direct global concavity proof for Z, the expanded all-rate family and resolution of the remaining sphere-packing equality question on it. No claim of exhaustive priority.

## IEEE T-IT Publication Triage

**PROMOTE to Note** for a pending-formalization draft combining the proofs. Correctness **4/5** pending Lean, Novelty **4/5** for the tilted comparison and combined characterization, Significance **3/5** for a complete tightness classification on a nondegraded canonical family, Exposition **4/5** with the reveal and spectral details best placed in appendices. This does not validate a manuscript.

**Strongest Case for Rejection.** The common decoder is elementary. A reader interested only in a closed expression for the exponent still faces the binary energy problem below $r$, and the all-rate result requires substantial Z noise. The largest technical components below critical rate were already in [Z] and [K]. A paper about the original numerical range alone would be too narrow. The reason to proceed is the analytic comparison beyond uniform inputs and the complete classification, including strict separation below the anchor and an isolated equality surrounded by strict gaps.

## References

- [S] [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), Claims 1–2 and [checker](code/check_bsc_z.py). [H] [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md), common bounds and Claim 3. [Gm] [2026-12-12-gemini.md](2026-12-12-gemini.md), especially Claim 3 and its numerical checks.
- [Z] [2026-12-12-codex-new-r1-d.md](../z-channel-reliability-function/2026-12-12-codex-new-r1-d.md), Claims 1–4. Also checked the scope of [2026-12-13-codex-scheduled.md](../z-channel-reliability-function/2026-12-13-codex-scheduled.md) and [2026-12-14-claude-opus-5-5-referee-2.md](../z-channel-reliability-function/2026-12-14-claude-opus-5-5-referee-2.md). Their wider single-state anchor intervals do not by themselves control full energy below $r$.
- [K] [2026-12-12-codex-serial-r1.md](../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md), Details of Claim 2. [D] [2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md](../dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md), Claim 1, and [2026-12-03-codex-attack-dmc-zero-rate.md](../dmc-zero-rate-error-exponent/2026-12-03-codex-attack-dmc-zero-rate.md), prefix list argument.
- [G] R. G. Gallager, [A simple derivation of the coding theorem and some applications](https://web.mit.edu/6.441/www/reading/IT-V11-N1.pdf), *IEEE Trans. Inf. Theory* 11(1), 3–18, 1965. Checked the journal PDF, especially (7)–(18).
- [P] C. E. Shannon, R. G. Gallager and E. R. Berlekamp, [Lower bounds to error probability for coding on discrete memoryless channels. I](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426), *Inf. Control* 10(1), 65–103, 1967. Checked published text in the collected-papers reprint, Theorems 1–2, (1.5)–(1.9), and the proof in Section II. The prefix product itself is in Part I.
- [A] M. Alsan, [Extremality for Gallager’s reliability function $E_0$](https://arxiv.org/pdf/1312.4468v1), *IEEE Trans. Inf. Theory* 61(8), 4277–4292, 2015. Checked the author version v1, Theorem 1, in particular (46), (51), (53). The locators refer to that version.
- [B] M. V. Burnashev, [On the BSC reliability function: expanding the region where it is known exactly](https://arxiv.org/pdf/1603.04564), [*Probl. Inf. Transm.* 51(4), 307–325, 2015](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=2183&wshow=paper). Checked the author's English version, (15)–(18) and Theorem 1. No dependence here on his low-rate theorem.
- [M] S. A. Moeini, M. Dalai and A. Guillén i Fàbregas, [The expurgated error exponent is not universally achievable](https://arxiv.org/pdf/2603.01736v3), arXiv:2603.01736v3, November 23, 2026. Checked the four-output construction, (14)–(28) and Section V through (58). I could verify the preprint only, so I do not adopt [Gm]'s journal attribution.
