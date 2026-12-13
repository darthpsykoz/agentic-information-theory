---
problem: random-insertion-channel
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Fair independent input loses a rate of order $q^4$ as the missing-insertion probability $q=1-p$ tends to zero. The limit inferior and limit superior of the normalized gap lie between two positive constants that differ by a factor of two. The lower bound comes from the interaction of two missing insertions. The converse removes the logarithmic factor in the $O(q^4\log^5(1/q))$ bound from [the previous attempt](2026-12-12-codex-new-r1-g.md).

The catalog's arbitrary-precision criterion was already met at every computable interior $p$. The normalized finite-block optimum brackets capacity within $\log_2(n+1)/n$ by revealing or discarding block lengths. Ahlswede and Wolfowitz had already established arbitrary-precision computability for channels without synchronization. A closed-form interior value remains open.

## Approach

At $p=1$ every emission contains a genuine bit followed by a fair bit. One missing insertion gives an input-independent ambiguity score. Two missing insertions can make the same output position eligible for either of two neighboring input bits. Summing conditional entropy over outputs shows that matching neighbors increase the score. A uniform lower bound on this effect gives strictly positive variance per input bit. For the converse, transfer the score to the output and bound the residual separately in the entropy variational inequality.

## Claims

Use bits throughout. Let $A_i=1$ when the insertion after bit $i$ is missing. For an $m$-bit input $x$, write $g_m(x;q)=H(A_1\mid Y,x)$ for its complete output and $\lambda_m(x)=[q^2]g_m(x;q)$. Use $U$ for fair independent bits and $e_i=2{\bf1}_{\{X_i=X_{i+1}\}}-1$. Let $I_{\rm iid}(1-q)$ be the fair iid information rate and $\Delta(q)=C_{\rm ins}(1-q)-I_{\rm iid}(1-q)$.

1. **[proved]** The limits
   $$
   V=\lim_{m\to\infty}\sum_{j\in\mathbb Z}\operatorname{Cov}_U\bigl(\lambda_m(X_{1:m}),\lambda_m(X_{1+j:m+j})\bigr),
   \qquad
   s=\lim_{m\to\infty}\mathbb E_U\!\left[\lambda_m(X_{1:m})\sum_{i=1}^{m-1}e_i\right]
   $$
   exist with exponentially decaying truncation errors. Also $V\ge s^2$ and $s\ge(139264\ln 2)^{-1}$.
2. **[proved]** The rate gap satisfies
   $$
   \frac{\ln 2}{2}V
   \le \liminf_{q\downarrow0}\frac{\Delta(q)}{q^4}
   \le \limsup_{q\downarrow0}\frac{\Delta(q)}{q^4}
   \le (\ln 2)V .
   $$
   A stationary symmetric binary Markov input with $\Pr(X_{i+1}=X_i)=(1+(\ln 2)s q^2)/2$ already gives a lower limit of at least $(\ln 2)s^2/2$ for its gain over fair iid input, divided by $q^4$.

## Details

### 1. The two-defect contribution

For a fixed $n$-bit input write $H_n(x;q)=H(A\mid Y,x)$. For a missing-insertion mask $M$, the genuine position of bit $\ell$ is $P_M(\ell)=2\ell-1-|M\cap[1,\ell-1]|$. The output length determines $k=|M|$, and compatible masks of that count have equal posterior weight. If $N_k(y)$ is their number, then
$$
H_n(x;q)=\sum_{k=0}^{n}q^k(1-q)^{n-k}2^{-(n-k)}
              \sum_{y\in\{0,1\}^{2n-k}}\phi(N_k(y)),
\qquad \phi(t)=t\log_2 t,\quad \phi(0)=0.
$$
For $k=1$, each output coordinate can be genuine for only one input index, by parity. Flipping output bits at the coordinates prescribed by that index maps the compatibility counts for any input to those for any other input. Consequently the input-dependent part of $[q^2]H_n(x;q)$ is
$$
G_n(x)=2^{-(n-2)}\sum_y\phi(N_2(y))\qquad(n\ge2).
$$

Fix an adjacent pair $i,i+1$ and compare an input with equal bits there to the input obtained by complementing its first $i$ bits. At $k=2$, even output coordinates can each be genuine for only one input index. At an odd coordinate the two possible genuine indices are adjacent. The sole coordinate where these fall on opposite sides of the cut is $j=2i-1$. At every other coordinate, flip the output bit if its possible genuine indices are on the complemented side, leaving unconstrained coordinates unchanged. Fix the output with coordinate $j$ omitted. Among masks satisfying the retained constraints, let $a,b$ count those requiring $x_i,x_{i+1}$ at $j$, respectively, and let $c$ count those leaving $j$ free. Summing over the two bits at $j$, the equal input minus the unequal input contributes
$$
\phi(c+a+b)+\phi(c)-\phi(c+a)-\phi(c+b).
$$
This is nonnegative by convexity. For $a,b\ge1$ it is at least $1/((a+b+c)\ln 2)$, by integrating $\phi''(t)=1/(t\ln 2)$ over the $a$-by-$b$ rectangle. Continuity handles $c=0$.

For $3\le i\le n-1$, take $M_0=\{i,i+1\}$ and $M_1=\{i-2,i-1\}$. They assign $x_i$ and $x_{i+1}$ to $j$, respectively. Sample fair input conditional on $x_i=x_{i+1}$, and generate an output with $M_0$. The $2^{n-2}$ shortened outputs from $M_0$ are equiprobable for each fixed $x$, since $j$ is genuine. Let $B_1$ be compatibility with $M_1$ when $j$ is ignored and put $N=a+b+c$. Without the input conditioning the output of $M_0$ consists of independent fair bits. Compatibility is a system of equalities on output coordinates. At most four indices move from $P_{M_0}(\ell)$ to $P_{M_1}(\ell)$, so $\Pr(B_1)\ge 2^{-4}$, also conditional on $x_i=x_{i+1}$. Conditioning on another equality can only reduce the additional rank of this system.

For $M=\{u,v\}$, $u<v$, the sum over $\ell$ of $|P_{M_0}(\ell)-P_M(\ell)|$ equals $|i-u|+|i+1-v|$. Write the two prefix counts as sums of threshold indicators for the ordered defect sites. The two indicator differences cannot have opposite nonzero signs at the same index, by the ordering. Each displacement is at most two, so the number of moved indices is at least $(|i-u|+|i+1-v|)/2$. Omitting comparisons involving $j$ discards at most two. The remaining equality edges from $P_{M_0}(\ell)$ to $P_M(\ell)$ form disjoint paths. Their partial map is strictly increasing with indegree and outdegree at most one, which excludes cycles. Each edge costs a factor of $1/2$ under the unconditional output law. The conditioning on $x_i=x_{i+1}$ costs at most a factor of two. Extending the sum over masks to all integer pairs therefore gives
$$
\mathbb E[N\mid x_i=x_{i+1}]
 \le 8\left(\sum_{k\in\mathbb Z}2^{-|k|/2}\right)^2
 =136+96\sqrt 2<272 .
$$
Under the conditional law, Cauchy–Schwarz gives $\mathbb E[{\bf1}_{B_1}/N]\ge\Pr(B_1)^2/\mathbb E N\ge1/(256\cdot272)$. Use only shortened outputs from $M_0$ in the nonnegative difference of the two $G_n$'s. Pairing fair inputs by prefix complementation yields $\mathbb E_U[G_n e_i]\ge1/(139264\ln 2)$ at every such interior edge. The other edges contribute nonnegatively.

### 2. Localization and the variance limit

Let $f_m(x;q)=H(A_1\mid Y_{1:m},x)$, and let $S_t$ sum a local score $t$ over complete consecutive windows. Knowing the earlier masks identifies the current output start. The chain rule gives the exact identity $H_n(x;q)=\sum_{m=1}^n g_m(x_{n-m+1:n};q)$. Revealing the length of the next $m$ inputs' output, or retaining only $m$ output bits, gives
$$
\mathbb E S_{g_m}(X)\le H(A\mid X,Y)\le\mathbb E S_{f_m}(X)+m.
$$
The previous attempt's fair-input localization estimate gives $0\le\mathbb E_U(f_m-g_m)\le K2^{-m/8}$ for $0\le q\le q_0=2^{-128}$. In that proof, sample two histories conditional on the input and $m$-bit output prefix. Swapping tails at a common boundary by $\lfloor m/2\rfloor$ exchanges suffixes and retains the first mask bits. On the event of no meeting, either one history has more than $m/64$ defects, with averaged probability at most $2\cdot 2^m q^{m/64}$, or at most $2^{mh(1/64)}$ candidate second masks need to be considered. For each such mask with no meeting, compatibility entails at least $\lfloor m/2\rfloor-1$ moved genuine positions within the prefix. The increasing partial map argument again gives one fair-bit equality per move under the first history's unconditional output given its mask. Binary entropy continuity bounds the averaged entropy gap by the binary entropy of the averaged no-meeting probability.

The output length determines the defect count, so $g_m=\sum_k q^k(1-q)^{m-k}b_{m,k}$ with $0\le b_{m,k}\le\binom{m}{k}$. Its first derivative at zero is constant in $x$. With one defect at site 1, the alternative location can move across each next site as long as the fair bit emitted at that site equals its genuine bit. The tests are independent and fair for every fixed input, and the posterior is uniform over compatible sites. If an output generated with a defect at site 1 has $D$ compatible sites, its contribution to the derivative is $D h(1/D)$, by summing the weights over all those sites. Denote centering under $U$ by a tilde. Expanding the first two count terms and bounding the probability of three or more defects gives $\widetilde g_m=q^2\widetilde\lambda_m+O(m^3q^3)$ uniformly when $mq\le1$.

The difference $g_{m+1}-g_m$, where $g_m$ reads the first $m$ inputs, is the conditional mutual information of $A_1$ and $A_{m+1}$ given the complete $(m+1)$-input output and the fixed input. Revealing $A_{m+1}$ strips the last emission and its independent fair bit. The difference therefore has nonnegative coefficients $d_{m,k}$ in the representation with weights $q^k(1-q)^{m+1-k}$, and $d_{m,0}=0$. Also $g_{m+1}\le f_m$ by retaining only the first $m$ output bits. Evaluating the $k=1,2$ terms at $q_0$ and using localization bounds $\mathbb E_U(d_{m,1}+d_{m,2})$ by $K'(2^{-1/8}/(1-q_0))^m$. Since $\lambda_{m+1}-\lambda_m=d_{m,2}-m d_{m,1}$ and $d_{m,k}\le\binom{m+1}{k}$, the increments decay exponentially in $L^2(U)$.

For a centered score $t$ of range $r$, put
$$
\|t\|_*=\lim_{N\to\infty}\sqrt{\operatorname{Var}_U(S_t(X_{1:N}))/N}.
$$
This limit exists by finite dependence, is at most $\sqrt{2r}\|t\|_2$, and obeys the triangle inequality by its finite-block versions. Thus $V_m=\|\widetilde\lambda_m\|_*^2$ converges exponentially. Similarly $s_m=\mathbb E_U[\lambda_m\sum_{i=1}^{m-1}e_i]$ converges exponentially by pairing each $L^2$ increment with an edge sum of norm $\sqrt m$. The extra edge has conditional mean zero given the old window. The long-block covariance per input bit between $S_{\widetilde\lambda_m}$ and the full edge sum tends to $s_m$. The fair edges are iid signs, so Cauchy–Schwarz gives $V_m\ge s_m^2$. Extract the second coefficient in the exact chain identity to get $\sum_{i=1}^{n-1}\mathbb E_U[G_n e_i]=\sum_{m=1}^n s_m$. The interior edge bound and Cesàro convergence give the asserted bound on $s$.

### 3. Achievability

With $S=|Y|$, let $D_Y=\mathbb E_S D(P_{Y\mid S}\Vert U_S)$. The entropy identity is
$$
I(X;Y)=n(1-h(q))+H(S)+H(A\mid X,Y)-D_Y .
$$
The inserted bits are recovered given $X,Y,A$, and under fair input, output bits conditional on the length are fair and independent. This proves the identity and gives $D_Y\le D(P_X\Vert U_n)$ by data processing. The chain bounds and localization yield $I_{\rm iid}(1-q)=1-h(q)+a(q)$, where $\mathbb E_U g_m\le a(q)=\lim_{r\to\infty}\mathbb E_U g_r\le\mathbb E_U f_m$. Put $m=\lceil160\log_2(1/q)\rceil$. The error in either fair mean is $O(q^{20})$, and $\|\widetilde f_m-\widetilde g_m\|_2=O(q^{10})$ by boundedness. For each $q$, take the long-block limit before sending $q$ to zero.

For a centered score $w$ of range $r$ and sup norm $M$ with $rM=o(1)$, the previous attempt's uniform log-moment expansion gives
$$
N^{-1}\log_2\mathbb E_U 2^{S_w(X_{1:N})}
=\frac{\ln 2}{2}\|w\|_*^2+O(r^2M^3)+o_N(1).
$$
To see the remainder, group $r$ consecutive starts into block sums bounded by $rM$. Blocks separated by a skipped block are independent. Expand the exponential moment in factors $e^{z Z_j}-1$ for these block sums $Z_j$ and group the terms by the length of the last consecutive selected segment. On $|z|\le1/(20rM)$ the factor moduli are below $1/10$. Inductively, the ratio of successive prefix moments differs from 1 by at most $\sum_{k\ge1}(2/10)^k<1/2$, using independence across the skipped block preceding the last segment. Its analytic log is uniformly bounded there. Cauchy's estimate bounds the tail after degree two at $z=\ln2$ by $O((rM)^3)$ per block. The first two coefficients of the full log are the centered mean and half the variance.

Use the entropy variational formula on inputs with $w=\widetilde g_m$. The chain lower bound and input-divergence upper bound on $D_Y$ give
$$
\Delta(q)\ge\mathbb E_U g_m-a(q)+\liminf_{n\to\infty}n^{-1}\log_2\mathbb E_U 2^{S_w}.
$$
Here $M=O(m^2q^2)$, $r=m$, and $\|w-q^2\widetilde\lambda_m\|_*=O(m^{7/2}q^3)$. The log-moment expansion and $V_m\to V$ give the lower limit.

For any stationary input, the normalized mutual information has a limit by subadditivity, since revealing a split yields at most the sum of the two block mutual informations. For the explicit Markov input with edge mean $\theta=(\ln 2)s q^2$, the length-$m$ density against fair bits is $\prod_{i=1}^{m-1}(1+\theta e_i)$. Its expected centered $g_m$ equals $\theta q^2 s_m+o(q^4)$, by expanding this product to first order with uniform remainder $O(m^2\theta^2)$ and using the uniform expansion of $\widetilde g_m$. The input divergence rate equals $1-h((1+\theta)/2)=\theta^2/(2\ln 2)+O(\theta^4)$. The score gain minus this cost is $(\ln 2)s^2 q^4/2+o(q^4)$.

### 4. Converse

For centered $t$ of range $r$, let $Bt$ read $t$ at stride two starting at its first output bit. Let $Tt(x)$ be the expected sum of $Bt$ over the starts in the first emission given the first $2r$ input bits. There are enough output bits for either start. When all these inputs emit pairs, the odd start reads $t$ on genuine bits and the even start has zero mean. Under each fixed mask, fair input gives fair output, so $T$ preserves centering. Put $E=T-\mathrm{Id}$. The probability of a defect within $2r$ sites is at most $2rq$, and conditional expectation for each of the at most two starts contracts $L^2(U)$ and sup norm. Thus $\|Et\|_b\le6rq\|t\|_b$ for $b=2,\infty$. Padding by unused trailing bits commutes with $T$.

Set $t=\widetilde f_m$ and $v=B(t-Et+E^2t-E^3t)$. Group its output windows by the input site that emitted their start. Since $T(t-Et+E^2t-E^3t)=t-E^4t$, the difference between $\mathbb E S_v(Y)$ and $\mathbb E S_t(X)$ per input bit is $O(m^4q^4 h(q))+o_n(1)$, uniformly in the input. For the boundary error, at most $O(m)$ input sites can lack enough remaining output, since each site emits at least one bit. Applying the entropy variational inequality conditional on $S$ gives
$$
\Delta(q)\le\mathbb E_U f_m-a(q)+
\limsup_{n\to\infty}n^{-1}\mathbb E_S\log_2\mathbb E_{U_S}2^{S_v}+o(q^4).
$$
Put $w=q^2B\widetilde\lambda_m$ and $\delta=v-w$, of range $O(m)$. The operator bounds and localization give $\|\delta\|_2=O(m^3q^3)$ and $\|\delta\|_\infty=O(h(q))$. For a centered score $u$ of range $r=O(m)$, group starts modulo $r$ and apply Hölder. Windows in each class are independent. When $r\|u\|_\infty=o(1)$, the resulting per-output-bit bound is $r^{-1}\log_2\mathbb E_U2^{ru}=O(r\|u\|_2^2)$, using centering in the Taylor bound. For fixed $\eta>0$, apply Hölder to $w+\delta$ with exponents $1+\eta$ and $1+1/\eta$. The scaled residual contributes $O_\eta(m^7q^6)=o(q^4)$. The score $(1+\eta)w$ has sup norm $O_\eta(m^2q^2)$, so the uniform log-moment expansion applies. The variance per site of $B\widetilde\lambda_m$ is $V_m$, since odd-lag covariances vanish and even-lag covariances reproduce those of the input score. With $\mathbb E S/n=2-q$, the upper limit is at most $(1+\eta)(\ln 2)V$. Letting $\eta$ tend to zero gives Claim 2.

## Verification

The problem has catalog status "Lean pending" and no paired frozen statement. The proof uses the simple channel that preserves the original bit and allows an insertion after the final bit. The finite checks in [the verification script](code/check_two_defect_score.py) test coefficient extraction, the prefix-complement pairing and the candidate-mask bound with exact arithmetic. Running the script with Python 3 from the repository root passed 139,387 exact checks, including coefficient identities and mask pairings through input length 7 and displacement checks through length 25. The catalog check, 170-file statement lock, and site build passed. The limiting bounds follow from the analytic argument above. Independent review and Lean formalization are pending.

## Dead Ends

Tilting the single-defect score gives no gain because that score is constant in the input at the high-insertion endpoint. The direct pressure expansion on the full transferred score gives a remainder larger than $q^4$. Estimating the transferred residual separately retains the $q^4$ scale. The lower bound charges the input entropy deficit and the converse charges the output entropy deficit over both phases. Determining the exact fourth-order coefficient requires a sharper comparison of these costs or a tighter converse.

## References

- [Prior attempt, 2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md), Claims 1 and 3 and the localization and optimization arguments. It gives the finite-block bracket and the high-insertion $O(q^4\log^5(1/q))$ bound.
- [R. L. Dobrushin, “Shannon's Theorems for Channels with Synchronization Errors,” 1967](https://www.mathnet.ru/eng/ppi1919) and [R. Ahlswede and J. Wolfowitz, “Channels without synchronization,” 1971, §3](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/channels-without-synchronization/77F5E0C4B25C6D2BF2650F18A543B0FA). These give the operational capacity framework and effective approximation.
- [B. Tegin and T. M. Duman, “Capacity Approximations for Insertion Channels with Small Insertion Probabilities,” author version v4, §§II–IV and Fig. 2(b)](https://arxiv.org/html/2411.14771v4). Section II defines the same simple channel. The expansion in Theorem 3 concerns $p\downarrow0$, and Fig. 2(b) gives a finite-block upper bound for this model. The [journal record](https://doi.org/10.1109/TIT.2025.3644665) was identified. The comparison uses the accessible author version.
- [R. Venkataramanan, S. Tatikonda and K. Ramchandran, “Achievable Rates for Channels With Deletions and Insertions,” author version v4, §IV](https://arxiv.org/pdf/1102.5112). This work derives Markov achievable bounds for the insertion-only specialization. Searches for high-insertion capacity asymptotics, almost-sure insertions, and fourth-order gaps to iid input did not locate a matching endpoint result. No priority claim is made beyond this comparison.
