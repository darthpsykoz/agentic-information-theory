---
problem: undetected-error-exponent-dmc
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This attempt proves a single-letter achievable bound on $E_u(W,R)$ for every strictly positive
DMC, valid at every rate $0<R<C$. It uses constant-composition random codes with a
likelihood-sum (Forney-type) erasure decoder. The key point is that the total error only has to
vanish, so the analysis can condition on a typical pair (sent codeword, output) at no cost.

1. **The bound.** In nats, with $\rho=R\ln2$,
   $$\ln 2\cdot E_u(W,R)\ \ge\ \max_P\ \max_{0<\lambda\le1}\frac{E^{cc}_P(\lambda)-\rho}{\lambda}.$$
   Here $E^{cc}_P(\lambda)$ is an entropic optimal-transport value, defined in Claim 1.
2. **What it recovers.**
   - Telatar's zero-rate value $F_W$ is reached with no expurgation step.
   - For the BSC it reduces exactly to Telatar's bound $(\delta_{GV}(R)-p)\log_2\frac{1-p}{p}$.
   - Near capacity it is at least $C-R$.
   - In the examples it lies below the straight-line converse, as it must, and the
     constant-composition gain over the i.i.d. ensemble is visible for asymmetric channels.
3. **Zero-rate window for every DMC.** The bound gives an explicit, non-asymptotic deficit
   $\le\sigma_{cc}(P)\sqrt{2\rho}+O(\rho)$. Here $\sigma_{cc}^2$ is the interaction variance of
   $\ln W(y\mid x)$ under $P\times PW$. Combined with a sharpened converse (the Gaussian-comparison
   route of the 2026-12-07 BSC window), this gives, for every strictly positive DMC,
   $$\sqrt{r_WF_W}\ \le\ \liminf_{\rho\downarrow0}\frac{F_W-\ln2\,E_u}{\sqrt\rho}\ \le\ \limsup_{\rho\downarrow0}\frac{F_W-\ln2\,E_u}{\sqrt\rho}\ \le\ \sqrt2\min_{P\in\Pi^*}\sigma_{cc}(P).$$
   This is the BSC window of
   [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md)
   extended to all DMCs; for the BSC both ends coincide with that window.
   - Both constants of that attempt's general-DMC theorem improve. In the three examples the
     upper constant improves by a factor of about $2.8$–$3.3$ and the lower constant by a factor
     of about $5.7$–$9.8$.
   - On 300 random channels with $|\mathcal X|,|\mathcal Y|\le3$, the window ratio
     (upper/lower) ranges from about $1.002$ to about $21$.

The frozen computability `Statement` is not resolved. No Lean module was written (see
Verification).

## Approach

**Direct problem.** The frozen `Statement` asks for a threshold machine for $E_u$ at a fixed
positive rate. The barrier recorded in [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md)
(Claim 1 and the small-crossover reduction) and
[2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md) (Claim 3) still
stands: such a machine would compute normalized limits of optimal minimum-distance functions. I
found no way past it. A computable *upper* bound already exists, the full MDG list-genie bound
([2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md), Claim 1). What was missing on
the achievability side was a single-letter general-DMC lower bound that matches the known
endpoints. That is what this attempt supplies.

**Prior achievability in this directory.**
- The general-DMC achievability of the 2026-12-07 attempts and the Lean Note uses pairwise
  likelihood-ratio tests. It pays the rate twice, once in the union over competitors for the
  total error and once in the union for the undetected error. This gives
  $F_P-O(\sqrt\rho)-\rho$, with crude Hoeffding constants.
- Telatar's BSC bound (MDG Eq. (18)) has no $-R$ term.
- The likelihood-sum decoder explains the difference. It bounds the *average* undetected error by
  $e^{-nT}$ exactly, by a change of measure. It also replaces the union over competitors in the
  total error by the typical value of a sum of $e^{n\rho}$ terms, in random-energy-model fashion.
  Conditioning on a typical (codeword, output) pair is free because the total error only has to
  vanish. This puts the logarithm *inside* the expectation over $(X,Y)$; Forney's ensemble
  bound has it outside. I did not complete a reliable comparison with Forney's bound (see Dead
  ends).

## Claims

Notation: natural logarithms; rates $\rho=R\ln2$ in nats; exponents in nats unless stated.
- $P$ is an input law, $Q=PW$ its output law, and $g(x,y)=\ln W(y\mid x)$.
- $\Pi(P,Q)$ is the set of joint laws with marginals $P$ and $Q$.
- $c_P=\sum_{x,y}P(x)W(y\mid x)g(x,y)$.
- $F_P=\sum_{x,x'}P(x)P(x')D(W_x\|W_{x'})$, $F_W=\max_PF_P$, and $\Pi^*=\arg\max F_P$.
- $D(J\|K)=\sum J\ln(J/K)$, also for unnormalized $K>0$.

1. **[proved]** (Constant-composition likelihood-sum achievability.) For every strictly positive
   DMC, every input law $P$ and every $0<R<C$,
   $$\ln2\cdot E_u(W,R)\ \ge\ T_P(\rho):=\min_{J\in\Pi(P,Q):\ I(J)\le\rho}\big[I(J)-\rho+c_P-E_J g\big]
   \;=\;\max_{0<\lambda\le1}\frac{E^{cc}_P(\lambda)-\rho}{\lambda},$$
   whenever $T_P(\rho)>0$. Here
   - $I(J)=D(J\|P\times Q)$;
   - $E^{cc}_P(\lambda)=\lambda c_P+\min_{J\in\Pi(P,Q)}D\big(J\,\|\,P\times Q\times W^\lambda\big)$,
     an entropic optimal-transport value computable by Sinkhorn iteration.

   The same holds with $\Pi(P,Q)$ replaced by $\{J:J_Y=Q\}$ (i.i.d. ensemble). In that case
   $E_P(\lambda)=-\sum_{x,y}P(x)W(y|x)\ln\sum_{x'}P(x')\big(W(y|x')/W(y|x)\big)^\lambda$. This
   is never larger than the constant-composition bound.

2. **[proved]** (Endpoints and special cases of Claim 1.)
   - (a) $T_P(\rho)\ge I(P,W)-\rho$. Hence $\max_PT_P\ge C\ln2-\rho$: the bound has slope at
     least $1$ at capacity.
   - (b) $T_P(\rho)\to F_P$ as $\rho\downarrow0$, so the bound recovers Telatar's zero-rate value
     $F_W$ with no expurgation step.
   - (c) For $\mathrm{BSC}_p$ with uniform $P$, $T_P(\rho)=(\delta_{GV}(R)-p)\ln\frac{1-p}p$, where
     $1-h_2(\delta_{GV})=R$. This is Telatar's bound (MDG Eq. (18)) for every $0<R<C$.
   - (d) If $I(P,W)\le\rho$ then $T_P(\rho)\le I(P,W)-\rho\le0$, as it must be.

3. **[proved]** (Explicit zero-rate achievability.) Let
   $$\mathrm{res}(x,y)=g(x,y)-E_Qg(x,\cdot)-E_Pg(\cdot,y)+E_{P\times Q}g ,$$
   and put $\sigma_{cc}^2(P)=E_{P\times Q}\mathrm{res}^2$ and $A_P=\max|\mathrm{res}|$. If $P$ is
   supported on inputs with at least two distinct rows, then $\sigma_{cc}(P)>0$. For every
   $0<\rho\le\sigma_{cc}^2/2$,
   $$T_P(\rho)\ \ge\ F_P-\sigma_{cc}(P)\sqrt{2\rho}-\tfrac{A_P}{3}e^{A_P\sqrt{2\rho}/\sigma_{cc}(P)}\,\rho .$$
   Hence $\limsup_{\rho\downarrow0}(F_W-\ln2\,E_u)/\sqrt\rho\le\sqrt2\min_{P\in\Pi^*}\sigma_{cc}(P)$.
   - For the BSC this is $\frac{\ln\frac{1-p}{p}}{\sqrt2}$, Telatar's constant.
   - The i.i.d. ensemble gives $\sigma_{iid}^2=\sigma_{cc}^2+\mathrm{Var}_P[E_Qg(X,\cdot)]$.
     This is never smaller, and strictly larger for some asymmetric channels.

4. **[proved]**, using the cited Sudakov–Fernique inequality through Lemma M of
   [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md).
   (Sharpened general-DMC converse.) Let
   $$r_W=\min_{s,s':\,W_s\ne W_{s'}}\ \frac{\min_x\mathrm{Var}_{W_x}\big[\ln\frac{W(Y|s)}{W(Y|s')}\big]}{\tfrac12\big(D(W_s\|W_{s'})+D(W_{s'}\|W_s)\big)} .$$
   Then $\liminf_{\rho\downarrow0}(F_W-\ln2\,E_u(W,R))/\sqrt\rho\ge\sqrt{r_WF_W}$. For the BSC
   this is $\ln\frac{1-p}p\sqrt{2p(1-p)}$, which is the lower end of the 2026-12-07 BSC window.
   It improves the general constant $\frac14\sqrt{v_WF_W/(2D_{\max})}$ of that attempt by at
   least a factor $4\sqrt2$.

5. **[heuristic]** (floating-point numerics for the listed channels and rates only, not
   interval arithmetic; code below.) The channels
   are BSC(0.1), a binary asymmetric channel and a ternary channel; the rates are
   $R/C\in\{0.01,0.1,0.25,0.5,0.75,0.9,0.99\}$. At every tested point:
   - $C-R\le\max_PT_P\le(1-R/C)F_W$, which checks Claim 2(a) and consistency with the
     straight-line converse;
   - the constant-composition bound is at least the i.i.d. bound, strictly so for the
     asymmetric channels;
   - $(F_W-T_{P^*}(\rho))/\sqrt\rho$ approaches $\sqrt2\sigma_{cc}(P^*)$ as $\rho\downarrow0$
     (Claim 3).

   On 300 random channels with $|\mathcal X|,|\mathcal Y|\le3$, the lower end of the window
   (Claim 4) is below the upper end (Claim 3).

6. **[heuristic]** The window between Claims 4 and 3 has two separate sources.
   - The converse uses worst-case increment variances: the minimum over the sent symbol and
     over symbol pairs, through $r_W$. A sharper converse would need the actual joint types of
     near-competitor triples.
   - The upper end is random-coding behaviour. Beating it requires codes with fewer
     near-competitors than random codes at pair-cost deviation of order $\sqrt\rho$. For the
     BSC this is exactly the question, open near $\delta=1/2$, of whether codes beating GV
     exist (Claim 7 of the 2026-12-07 attempt).

## Details

### 1. Proof of Claim 1

**Code and decoder.** Let $P_n$ be $n$-types with $P_n\to P$ and $\mathrm{supp}P_n=\mathrm{supp}P$.
Draw $2M$ codewords independently and uniformly from the type class $T_{P_n}$, where
$M=\lceil 2^{nR}\rceil\le e^{n\rho}+1$. Fix $T>0$. The decoder outputs $j$ iff
$$\sum_{i\ne j}W^n(y\mid x_i)\ \le\ e^{-nT}\,W^n(y\mid x_j),$$
and erases otherwise.
- **Uniqueness.** If $y$ satisfied this for $j\ne k$, then $W^n(y|x_k)\le e^{-nT}W^n(y|x_j)$
  and $W^n(y|x_j)\le e^{-nT}W^n(y|x_k)$. Both are positive, so this contradicts $T>0$. Hence the
  decoding regions $D_j$ are disjoint.

**Undetected error: deterministic, for every codebook.** By change of measure,
$$\sum_{i\ne j}P_i(D_j)=E_j\Big[\mathbf 1_{D_j}\sum_{i\ne j}\frac{W^n(Y|x_i)}{W^n(Y|x_j)}\Big]\le e^{-nT}.$$
Summing over $j$ gives $\sum_iP_{u}(i)\le 2Me^{-nT}$.

**Total error: ensemble average.** Fix $j$ and condition on $x_j\in T_{P_n}$ and $y$. Let
$\hat J_j$ be the joint type of $(x_j,y)$. By the conditional law of large numbers,
$P(\|\hat J_j-P_n\circ W\|_\infty>\eta)\to0$ uniformly. In particular the type $Q_y$ of $y$
is within $\eta$ of $Q$.

The other codewords are independent of $(x_j,y)$ and uniform on $T_{P_n}$. For a joint type
$J$ of $(x',y)$ with marginals $(P_n,Q_y)$, let $N_J$ be the number of $i\ne j$ with joint type
$J$. By the standard type-class bound,
$$E N_J\le 2M(n+1)^{|\mathcal X||\mathcal Y|}e^{-nI(J)} .$$
Moreover $W^n(y|x_i)/W^n(y|x_j)=e^{n(E_Jg-E_{\hat J_j}g)}$. Put $\rho'=\rho+\epsilon$. Then
$$P_j(\text{fail})\le o(1)+\sum_{J:I(J)>\rho'}EN_J+e^{nT}\!\!\sum_{J:I(J)\le\rho'}EN_J\,e^{n(E_Jg-E_{\hat J_j}g)} .$$
- The middle sum is at most $\mathrm{poly}(n)e^{-n\epsilon}$.
- The last term is at most $\mathrm{poly}(n)\exp\{n[T-\min_{J}(I(J)-\rho-E_Jg+E_{\hat J_j}g)]\}$.

Let $n\to\infty$ and $\eta\to0$. By continuity of the convex program in its marginals and in
$\rho'$ (Slater: $P\times Q$ is strictly feasible), the minimum tends to $T_P(\rho)$ as
$\epsilon\to0$. So $E[P_j(\mathrm{fail})]\to0$ for every $T<T_P(\rho)$.

**Expurgation to maximal errors.** Pick a codebook whose average total error $\bar\epsilon_n$
is at most the ensemble average, so $\bar\epsilon_n\to0$. By Markov's inequality, at least half
of the $2M$ messages satisfy both $P_{tot}(i)\le4\bar\epsilon_n$ and $P_u(i)\le4e^{-nT}$. Keep
$M$ of them and keep their original regions $D_j$; outputs in a removed region become erasures.
Then:
- the total error of each kept message is unchanged;
- the undetected error of each kept message can only decrease.

Hence every $E<T/\ln2$ is achievable, and $\ln2\cdot E_u\ge T_P(\rho)$.

**Duality.** $I(J)$ is convex on $\Pi(P,Q)$ and $E_Jg$ is linear, and Slater holds. With
multiplier $\mu\ge0$ for $I(J)\le\rho$ and $\lambda=1/(1+\mu)\in(0,1]$, the Lagrangian is
$$(1+\mu)(I-\rho)-E_Jg=\lambda^{-1}\big[D(J\|P\times Q\times W^\lambda)-\rho\big].$$
Adding $c_P$ gives the max-over-$\lambda$ form.

**The i.i.d. variant.** Drop the $X$-marginal constraint. The count bound becomes
$EN_J\le2M\,\mathrm{poly}(n)e^{-nD(J\|P\times Q)}$, with $D(J\|P\times Q)$ in place of $I(J)$.
The inner minimum is then explicit:
$$\min_{J_Y=Q}D(J\|PQW^\lambda)=-E_Q\ln\sum_{x'}P(x')W(y|x')^\lambda .$$
This gives $E_P(\lambda)$. Since $\Pi(P,Q)\subset\{J_Y=Q\}$, the constant-composition minimum is
at least the i.i.d. one, so the constant-composition bound is at least the i.i.d. bound.

### 2. Proof of Claim 2

- **(a)** Take $\lambda=1$. Since $\Pi(P,Q)\subset\{J_Y=Q\}$,
  $$E^{cc}_P(1)\ge c_P-E_Q\ln\sum_{x'}P(x')W(y|x')=c_P-E_Q\ln Q=I(P,W).$$
  In fact the minimizer over $\{J_Y=Q\}$ is $J=P\circ W\in\Pi(P,Q)$, so equality holds.
- **(b)** Follows from Claim 3.
- **(c)** For uniform $P$ on the BSC, every $J\in\Pi(P,Q)$ is determined by
  $J(x'\ne y)=\delta$. Then $I(J)=\ln2-h(\delta)$ and $E_Jg=(1-\delta)\ln(1-p)+\delta\ln p$.
  - **Objective.** The objective is $f(\delta)=\ln2-h(\delta)-\rho+(\delta-p)L_e$, with
    $L_e=\ln\frac{1-p}p$. Its derivative is $f'(\delta)=L_e-\ln\frac{1-\delta}\delta$, which is
    positive for $\delta>p$. So $f$ is increasing on $(p,1)$.
  - **Feasible set.** $\ln2-h(\delta)\le\rho$ means $\delta\in[\delta_{GV},1-\delta_{GV}]$, and
    $\delta_{GV}>p$ because $\rho<C$.
  - **Value.** The minimum is at $\delta=\delta_{GV}$, where the constraint binds:
    $T_P=(\delta_{GV}-p)L_e$.
  - The numerics check this to $10^{-6}$.
- **(d)** If $I(P,W)\le\rho$, then $J=P\circ W$ is feasible and gives the value
  $I(P,W)-\rho+c_P-c_P$.

### 3. Proof of Claim 3

Decompose $g=m+\alpha(x)+\beta(y)+\mathrm{res}$, with $m=E_{P\times Q}g$,
$\alpha=E_Qg(x,\cdot)-m$, $\beta=E_Pg(\cdot,y)-m$. Then $\mathrm{res}$ has zero conditional means
under $P\times Q$ in each coordinate.

**Lower bound on the OT value.** The Donsker–Varadhan inequality, for unnormalized $K$, states
$D(J\|K)\ge E_Jf-\ln\sum K e^{f}$. Apply it with $f=-\lambda(\alpha(x)+\beta(y))$; then
$E_Jf=0$ for $J\in\Pi(P,Q)$. This gives
$$\min_{J\in\Pi}D(J\|PQW^\lambda)\ge-\ln E_{P\times Q}e^{\lambda(m+\mathrm{res})}=-\lambda m-\ln E e^{\lambda\,\mathrm{res}} .$$

**Cumulant bound.** For a centred variable with $|Z|\le A$ and variance $\sigma^2$,
$\ln Ee^{\lambda Z}\le\frac{\lambda^2\sigma^2}{2}(1+\frac{\lambda A}{3}e^{\lambda A})$, by
expanding the exponential series and using $E|Z|^k\le A^{k-2}\sigma^2$. Since $c_P-m=F_P$,
$$E^{cc}_P(\lambda)\ge\lambda F_P-\frac{\lambda^2\sigma_{cc}^2}2\Big(1+\frac{\lambda A_P}3e^{\lambda A_P}\Big).$$

**Choice of $\lambda$.** Take $\lambda=\sqrt{2\rho}/\sigma_{cc}$, which is at most $1$ when
$\rho\le\sigma_{cc}^2/2$. Then $\lambda\sigma_{cc}^2/2+\rho/\lambda=\sigma_{cc}\sqrt{2\rho}$, and
the correction term equals $\frac{A_P}{3}e^{\lambda A_P}\rho$. Claim 1 now gives the inequality.

**Positivity of $\sigma_{cc}$.** If $\mathrm{res}\equiv0$ on $\mathrm{supp}P\times\mathcal Y$,
then $W(y|x)=e^{m+\alpha(x)+\beta(y)}$. Summing over $y$ forces $\alpha$ to be constant, so all
rows in the support are equal.

**BSC.** With uniform $P$, $\mathrm{res}=\pm\frac12\ln\frac{1-p}p$, so
$\sigma_{cc}=\frac12\ln\frac{1-p}p$.

**i.i.d. variant.** There only $\beta$ can be removed, so $\sigma_{iid}^2=E\,(\alpha+\mathrm{res})^2$.

### 4. Proof of Claim 4

The structure is that of Claim 5 of the 2026-12-07 attempt, with two changes:
- Lemma M (sharp minoration) is used in place of the crude constant;
- the $\epsilon$-dependent constant-fraction averaging of its Claim 3 is used.

Fix a code with maximal total error $\le\varepsilon_0<1$ and decoding regions $D_j$. Write
$\mu_{ji}=\sum_kD(x_{jk}\|x_{ik})$ and $\phi_k^{(s)}(y)=\ln\frac{W(y|s)}{W(y|x_{jk})}+D(x_{jk}\|s)$.
Put $V_i=\sum_k\phi_k^{(x_{ik})}(Y_k)$. Then $\mathrm{LLR}_{ji}=\mu_{ji}-V_i$. Under $P_j$ the
$\phi$ are centred and bounded by $2B$. The change of measure $(*)$ of that attempt gives, for
any message set $\mathcal G$,
$$P_{u,\max}\ge\frac{|\mathcal G|}{M}e^{-nT}\min_{j\in\mathcal G}P_j\big(D_j\cap\{\min_i\mathrm{LLR}_{ji}\le nT\}\big).$$

Fix $\epsilon\in(0,1/4)$ and set
$$\kappa=(1-2\epsilon)\sqrt{r_WF_W\rho},\qquad\tau=\epsilon\sqrt\rho .$$
Let $G_0=\{j:\mu_{ji}>n(F_W-\kappa)\ \forall i\ne j\}$ and $M_0=|G_0|$.

**Case (a): $|G_0^c|\ge M/2$.** Each $j\notin G_0$ has a competitor $i$ with $\mu_{ji}\le n(F_W-\kappa)$.
Since $\mathrm{Var}V_i\le4B^2n$, Chebyshev's inequality gives $\mathrm{LLR}_{ji}\le n(F_W-\kappa)+n^{3/4}$
with probability $1-o(1)$.

**Case (b): $M_0\ge M/2$.**
- **Plotkin step.** By `quadratic_plotkin`, $\sum_{i,j\in G_0}\mu_{ji}\le M_0^2nF_W$. So the
  nonnegative excesses $X_{ji}=\mu_{ji}-n(F_W-\kappa)$ ($i\ne j$) average at most
  $n(\kappa+F_W/(M_0-1))$.
- **Near pairs.** By Markov's inequality, the fraction of ordered pairs with
  $\mu_{ji}\ge n(F_W+\tau)$ is at most $(\kappa+o(1))/(\kappa+\tau)$. So at least a fraction
  $f=\tau/(\kappa+\tau)-o(1)$ of ordered pairs are near, and $f>0$ depends only on $\epsilon$
  and $W$.
- **Rows with many near competitors.** By averaging, at least $fM_0/3$ rows $j$ have at least
  $f(M_0-1)/3$ near competitors. Call this set $N_j$; then $\ln|N_j|=n\rho-O(1)$.
- **Increment energy.** For $i\ne i'\in N_j\subset G_0$, both $\mu_{ii'}$ and $\mu_{i'i}$
  exceed $n(F_W-\kappa)$. The increment $V_i-V_{i'}$ is a sum of independent centred terms. At
  each coordinate its variance is
  $\mathrm{Var}_{W_{x_{jk}}}[\ln W(Y|x_{ik})-\ln W(Y|x_{i'k})]$, which is at least
  $r_W\cdot\frac12(D(x_{ik}\|x_{i'k})+D(x_{i'k}\|x_{ik}))$; when the two rows are equal, both
  sides are $0$. Summing,
  $$E(V_i-V_{i'})^2\ge r_W(\mu_{ii'}+\mu_{i'i})/2>r_Wn(F_W-\kappa)=:2\nu .$$
- **Minoration.** Lemma M with $m=|N_j|$, $\beta=\rho^{1/3}$, and
  $E\max_{i\le m}g_i\ge(1-\epsilon)\sqrt{2\ln m}$, followed by McDiarmid's inequality, gives
  with probability $1-o(1)$
  $$\max_{N_j}V_i\ge n\big[(1-\epsilon)\sqrt{r_W(F_W-\kappa)\rho}-C_W\rho^{2/3}\big]-o(n).$$
- **Conclusion of case (b).**
  $\min_i\mathrm{LLR}_{ji}\le n\big[F_W+\tau-(1-\epsilon)\sqrt{r_W(F_W-\kappa)\rho}+C_W\rho^{2/3}\big]+o(n)$.

**Combining the cases.** In both cases a set $\mathcal G$ of at least $c(\epsilon)M$ messages
satisfies $\min_i\mathrm{LLR}_{ji}\le nT$ with probability $1-o(1)$. Intersecting with $D_j$,
which has $P_j(D_j)\ge1-\varepsilon_0$, gives
$$F_W-\ln2\,E_u\ \ge\ \min\big\{\kappa,\ (1-\epsilon)\sqrt{r_W(F_W-\kappa)\rho}-\epsilon\sqrt\rho-C_W\rho^{2/3}\big\}.$$
Divide by $\sqrt\rho$, let $\rho\to0$ (so $\kappa\to0$), and then let $\epsilon\to0$. The limit
is $\sqrt{r_WF_W}$.

**BSC check.** The only distinct pair gives variance $4p(1-p)L_e^2$ under either row, and
$J=(1-2p)L_e$, so $r_W=4p(1-p)L_e/(1-2p)$. With $F_W=(1-2p)L_e/2$, this gives
$\sqrt{r_WF_W}=L_e\sqrt{2p(1-p)}$.

**Comparison with the 2026-12-07 constant.** There, $v_W\le\min_x\mathrm{Var}$ and
$J\le D_{\max}$, so $r_W\ge v_W/D_{\max}$. Therefore
$\sqrt{r_WF_W}\ge4\sqrt2\cdot\frac14\sqrt{v_WF_W/(2D_{\max})}$.

**Consistency check.** Claim 4 (lower end) $\le$ Claim 3 (upper end) must hold for every
channel. It was checked on 300 random channels with $|\mathcal X|,|\mathcal Y|\in\{2,3\}$.

## Verification

**Code.** [`code/cc_likelihood_sum_bound.py`](code/cc_likelihood_sum_bound.py) uses numpy and
scipy and is deterministic.
- `python3 cc_likelihood_sum_bound.py` handles the three example channels (about 50 s).
- `python3 cc_likelihood_sum_bound.py --random` runs the 300-channel window check, seed 1.

The script computes:
- $T_P(\rho)$ by log-domain Sinkhorn for the OT value (tolerance $10^{-14}$), followed by a
  bounded scalar search over $\lambda\in(0,1]$;
- the maximum over $P$ by a simplex grid with Nelder–Mead refinement.

It asserts:
- constant-composition $\ge$ i.i.d.;
- $C-R\le\max_PT_P\le$ straight-line converse;
- the BSC identity of Claim 2(c), to $10^{-6}$;
- lower end $\le$ upper end on all 300 random channels.

**Channels.**
- BSC(0.1).
- BAC $=\begin{pmatrix}0.9&0.1\\0.3&0.7\end{pmatrix}$.
- T3 $=\begin{pmatrix}0.8&0.1&0.1\\0.1&0.7&0.2\\0.25&0.25&0.5\end{pmatrix}$, with $P^*=(\frac12,\frac12,0)$.

Zero-rate constants for $(F_W-\ln2\,E_u)/\sqrt\rho$, in nats per $\sqrt{\text{nats}}$:

| channel | $F_W$ (nats) | new upper $\sqrt2\sigma_{cc}$ | i.i.d. $\sqrt2\sigma_{iid}$ | new lower $\sqrt{r_WF_W}$ | 12-07 upper | 12-07 lower |
|---|---|---|---|---|---|---|
| BSC(0.1) | 0.87889 | 1.55367 | 1.55367 | 0.93220 | 4.35028 | 0.16479 |
| BAC | 0.45668 | 1.05465 | 1.05802 | 0.64584 | 3.48206 | 0.10738 |
| T3 | 0.67312 | 1.32847 | 1.32901 | 0.70438 | 3.93047 | 0.07157 |

- **Window ratios** (upper/lower): 1.667, 1.633 and 1.886. For the BSC, 1.667 is
  $1/(2\sqrt{p(1-p)})$.
- **Convergence check.** The computed $(F_W-T_{P^*}(\rho))/\sqrt\rho$ at
  $\rho=10^{-4},10^{-5},10^{-6}$ equals the upper constant to within $2\cdot10^{-5}$ for all
  three channels.
- **Random channels.** Over 300 random channels, upper/lower ranges over
  $[1.0016,20.63]$ with median $1.96$, and $\sigma_{cc}/\sigma_{iid}\in[0.925,1]$.

Positive-rate values, in bits:

| channel | $R/C$ | $\max_PT_P$ (cc) | i.i.d. | $C-R$ | straight line |
|---|---|---|---|---|---|
| BSC(0.1) | 0.10 | 0.84060 | 0.84060 | 0.47790 | 1.14117 |
| BSC(0.1) | 0.50 | 0.33720 | 0.33720 | 0.26550 | 0.63399 |
| BSC(0.1) | 0.90 | 0.05543 | 0.05543 | 0.05310 | 0.12680 |
| BAC | 0.10 | 0.44176 | 0.44133 | 0.26700 | 0.59296 |
| BAC | 0.50 | 0.18191 | 0.18161 | 0.14834 | 0.32942 |
| BAC | 0.90 | 0.03074 | 0.03072 | 0.02967 | 0.06588 |
| T3 | 0.10 | 0.64587 | 0.64578 | 0.37810 | 0.87399 |
| T3 | 0.50 | 0.26061 | 0.26054 | 0.21006 | 0.48555 |
| T3 | 0.90 | 0.04361 | 0.04360 | 0.04201 | 0.09711 |

For the BSC the cc value equals Telatar's $(\delta_{GV}-p)L$ to 8 digits
(0.84060236, 0.33720321 and 0.05543478). For comparison, the MDG upper bound for BSC(0.1) at
$R=C/2$ is $0.3947$ nats, that is $0.5694$ bits.

**What the numerics do not establish.** They are floating-point evaluations, not interval
arithmetic. They support Claims 1–4, which are proved by hand, and they support Claim 5 only
for the listed points.

**By hand.**
- The duality in Claim 1, including the direction of the Slater/Lagrange step.
- The BSC reduction of Claim 2(c).
- The Donsker–Varadhan step and the cumulant bound in Claim 3.
- The increment-energy inequality and the case bookkeeping in Claim 4, re-derived against
  Claims 3 and 5 of the 2026-12-07 attempt.

**Lean.** None was written. Claim 1 needs constant-composition random coding with the method of
types against the frozen operational definition, which is far beyond this session's budget.
Claim 4 rests on Sudakov–Fernique, which is not in Mathlib; the 2026-12-07 referee noted the
same. The non-asymptotic form of Claim 3 is the natural Lean target, because it needs only
Chernoff-type inequalities on top of a type-class counting lemma.

## Dead ends

- **Pairwise thresholds at positive rate.** The decoder "accept $j$ iff
  $\mathrm{LLR}_{ji}\ge nT$ for all $i$" loses an additive $\rho$, so it cannot reach Telatar's
  BSC bound. It also vanishes at $\rho=I/2$ instead of at capacity: $\lambda=1$ gives
  $I-2\rho$. The likelihood-sum decoder removes both losses. This is why the 2026-12-07 general
  achievability carries "$-\rho$".
- **$\lambda>1$ in Claim 1.** Markov's inequality with a moment $\lambda>1$ forces
  $(\sum Z)^\lambda\le M^{\lambda-1}\sum Z^\lambda$. The result is $E_P(\lambda)/\lambda-\rho$.
  This is never better than $\lambda=1$, because $E_P$ is concave with $E_P(0)=0$.
- **Comparison with Forney (1968) failed: wrong formula from memory.** I coded Forney's
  undetected exponent at erasure exponent $0$ as I recalled it:
  $\max_P\max_{0<s\le r\le1}[E_0(s,r)-r\rho]/s$, with
  $E_0(s,r)=-\ln\sum_y(\sum_xPW^{1-s})(\sum_xPW^{s/r})^r$.
  - After a finer optimization, this expression exceeds valid converses.
    - For BAC(0.1,0.3) at $R/C=0.99$ it gives $0.00763$ bits, against the straight-line
      converse $0.00659$.
    - For the ternary channel at $\rho=10^{-5}$ it exceeds $F_W$.
  - So the formula as recalled is **not** Forney's bound, or it is missing a constraint. The
    comparison, and a derived claim that Forney's bound already attains $F_W$ with a larger
    square-root constant, were withdrawn before commit.
  - Re-doing the comparison needs Forney's paper in hand. (Claim 1 is checked against the
    converses at every tested point and never violated them.)
- **Matching the two ends of the window.** The converse controls increment energies only
  through the worst-case ratio $r_W$, with a minimum over the sent symbol $x$ and over pairs
  $(s,s')$. The achievability constant is an average over $P^*\times Q^*$. Closing the gap
  needs the near-competitor *triples* $(x_j,x_i,x_{i'})$ to have near-product joint type. The
  Plotkin step forces this only for the averaged quadratic form, not for triples. For the BSC
  the remaining gap is the GV-near-$1/2$ question recorded in the 2026-12-07 attempt.
- **Frozen `Statement`.** Claim 1 is a computable lower bound. The full MDG bound is a
  computable upper bound. They do not meet at any interior rate, and nothing here gives an
  effective modulus between them.

## What remains open

- The frozen computability question.
- Whether $\max_PT_P(\rho)$ equals $E_u$ at any interior rate of any channel. Most likely it
  does not at low rates: for the BSC it is the GV-type value.
- The exact zero-rate constant inside $[\sqrt{r_WF_W},\sqrt2\min\sigma_{cc}]$.
- Whether the slope at capacity is exactly $1$. Claim 2(a) shows slope $\ge1$; the best
  converse slope is $\kappa_W>1$ (2026-12-04, Claim 2).

## Novelty check

- **MDG, arXiv:2610.15420 (HTML read for this attempt).** It states an achievability bound only
  for the BSC: Telatar's bound, Eq. (18). For general DMCs it names Forney, Telatar–Gallager and
  Merhav without formulas.
- **Accepted Note `paper/bsc-undetected-zero-rate-sqrt/main.tex`.** It credits Telatar with the
  BSC achievability. It says the general-DMC $O(\sqrt R)$ achievability "plausibly follows from
  Telatar's positive-rate construction".
- **Searches.**
  - "undetected error exponent vanishing erasure probability typical random code achievable
    bound general DMC" returned Merhav's typical-random-code exponents (arXiv:1708.07301, for
    ordinary decoding), Truong–Guillén i Fàbregas (arXiv:2211.12238) and Hayashi–Tan
    (arXiv:1407.0142).
  - Hayashi–Tan treat moderate-deviation and mixed regimes, not a fixed-rate exponent.
- **Not accessible.** Telatar's thesis (§4.4) and Telatar–Gallager, ISIT 1994, could not be
  read; earlier passes hit HTTP 429 on MIT DSpace.
- **Assessment.** Because Claim 2(c) reproduces Telatar's BSC formula exactly, Telatar's
  general-DMC construction may well be equivalent to the i.i.d. form of Claim 1. Novelty is
  therefore claimed only for:
  - the constant-composition OT form;
  - its explicit zero-rate constant $\sigma_{cc}$;
  - the general-DMC converse constant $\sqrt{r_WF_W}$;
  - the resulting two-sided window for every DMC.

  Even these should be re-checked against Telatar's thesis when it becomes reachable.

## References

- Prior attempts:
  - [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md)
    (Lemma M, change of measure $(*)$, BSC window);
  - [2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md](2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md)
    (`quadratic_plotkin` and the Lean theorem);
  - [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md) (computable MDG bound,
    capacity slope $\kappa_W$);
  - [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) and
    [2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md) (computability
    barrier);
  - [2026-12-07-claude-opus-5-5-referee-full-paper.md](2026-12-07-claude-opus-5-5-referee-full-paper.md).
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, arXiv:2610.15420 (Eqs. (4), (6), (18)).
- G. D. Forney Jr., IEEE Trans. Inf. Theory 14(2):206–220, 1968 (erasure bound, $E_0(s,\rho)$).
- İ. E. Telatar, Ph.D. thesis, MIT, 1992, §4.4 (as quoted by MDG Eq. (18)); not read directly.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., 2011 (method of types).
- N. Merhav, "Error exponents of typical random codes," arXiv:1708.07301.
- M. Hayashi and V. Y. F. Tan, "Asymmetric evaluations of erasure and undetected error
  probabilities," arXiv:1407.0142.
- X. Fernique 1975; S. Chatterjee, arXiv:math/0510424 (Sudakov–Fernique).
