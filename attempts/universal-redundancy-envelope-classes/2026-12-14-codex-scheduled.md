---
problem: universal-redundancy-envelope-classes
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I address the **large alphabets** question in the problem file. For expected minimax redundancy on the full $k$-symbol simplex, replacing fixed sample size $n$ by $k$ independent Poisson channels at mean $n/k$ misses **one nat per block** when $k/n\to\infty$. I also get bounded error for $k$ proportional to $n$, and a sharp threshold for when a one-variable on-off formula suffices in the sparse regime.

## Approach

The fixed power-law question has an informal solution in [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) and an audit in [2026-12-12-gemini-4-neon-audit-envelope.md](2026-12-12-gemini-4-neon-audit-envelope.md). I checked the leading-order argument there. Under slack, summing the scalar peak radii gives the two distinct integrals by monotone Riemann sums. The fixed head costs logarithmically and the regret time shift is lower order. At equality the model is a singleton. Here all coordinates share a **total** budget, so the same sum of peak radii would ignore the essential constraint. The entry has Lean status pending and I found no paired statement.

I use the optimal **average-constrained** scalar output as a reference law on the count slice. The key term is the expectation of a convex sequence under Poisson versus binomial sampling. Near zero its second difference diverges at exactly the rate needed to leave an order-one correction. A small change to the reference law controls inputs far from the scalar optimizer.

## Claims

Use nats, $m=n/k$, $L=\log(1/m)$, $P_x=\mathrm{Pois}(x)$ and
$$
 C(m)=\sup_{X\ge0,\ E X\le m} I(X;Y),\qquad Y\mid X=x\sim P_x.
$$
Let $R(n,k)$ denote the expected minimax KL redundancy for $n$ iid draws on $k$ labelled symbols, with unrestricted coding distribution. Let $C_2(m)$ be the best scalar on-off information with mean $m$, explicitly
$$
 \max_{a\ge m}\left[H_2(mh(a))-\frac ma H_2(1-e^{-a})\right],
 \qquad h(x)=\frac{1-e^{-x}}x,\quad h(0)=1,
$$
where $H_2$ is binary entropy. The positive count, if any, identifies the nonzero input. The maximum exists since the function is continuous, positive for $a>m$ and tends to zero at infinity by the input entropy bound.

1. **[proved]** As $n\to\infty$, uniformly on any compact subinterval of $0<m<\infty$, $R(n,k)=kC(m)+O(1)$. In particular the limit of $R/n$ when $k/n\to c\in(0,\infty)$ is $cC(1/c)$.
2. **[proved]** For $n\to\infty$ and $k/n\to\infty$ with no further relation,
$$
 R(n,k)=kC(m)+1+O(1/L+1/n).
 \tag{1}
$$
In particular $R/n=L-\log L+\log 2-1+o(1)$.
3. **[proved]** As $m\downarrow0$,
$$
 mL\log\big(C(m)-C_2(m)\big)\longrightarrow -4/e.
 \tag{2}
$$
Thus in (1) one may replace $C$ by $C_2$ with $o(1)$ total error if $\limsup mL\log k<4/e$. If $\liminf mL\log k>4/e$, the resulting underestimate tends to infinity.
4. **[proved]** For $n=10000$ and $k=500000000\cdot 2^{144271}$, $0.9999\le R(n,k)-kC(n/k)\le1.0002$. This is a finite inequality by rational arithmetic.

## Details

### Scalar duality

An optimal law exists. The mean constraint is weakly compact by tightness and lower semicontinuity. Output entropy is continuous there since a count tail of mass $p$ contributes at most $-p\log p+p\log(e(1+m/p))$ by comparison with a geometric distribution, and $p$ tends uniformly to zero. Conditional entropy is continuous by the same geometric bound $\log(e(1+x))$ and truncation in $x$. The capacity is concave, finite, and unbounded. For the last fact take any finite number of equiprobable intensities $jD$, $1\le j\le r$, and let $D$ grow. Nearest-neighbor error tends to zero by Chebyshev. Thus every supporting slope $\lambda$ at $m>0$ is positive, and the optimum uses the full mean.

Write $Q$ for the optimal output, $b=C(m)-\lambda m$, $g_j=\log(j!Q(j))$, and
$$
 F(x)=b+\lambda x-D(P_x\|Q)
 = b+(1+\lambda)x-x\log x+E_{P_x}g_Y\ge0.
 \tag{3}
$$
Indeed the optimizing prior maximizes $I-\lambda E X$. Mixing in mass $\epsilon$ at $x$ gives information at least $(1-\epsilon)C(m)+\epsilon D(P_x\|(1-\epsilon)Q+\epsilon P_x)$ by the chain rule. Pass to the limit. Equality in (3) holds almost surely by averaging. In particular $b\ge-g_0\ge0$. The sequence $g$ is convex by Cauchy-Schwarz on the moments of $e^{-X}dP_X$. It is bounded below by an affine function and above by $\log j!$, justifying Poisson differentiation. With $\Delta$ the forward difference,
$$
 F''(x)=E_{P_x}\Delta^2g_Y-1/x \quad(x>0).
 \tag{4}
$$

For later use, the mass $p_j$ of $X$ in $[j,j+1)$ for $j\ge1$ satisfies
$$
 p_j\le \exp(1-\lambda j).
 \tag{5}
$$
Condition on that interval when it has positive mass. The average divergence to $Q$ there is at most the conditional mutual information plus $\log(1/p_j)$ by mixture domination. The information is at most one by using $P_j$ as reference and $\log t\le t-1$. Apply (3) with equality. On compact mean ranges $\lambda$ is bounded above and away from zero by concavity and unboundedness. All fixed moments are then uniformly bounded. Also $g_0,g_1,g_2$ are uniformly bounded since a fixed interval bounded away from zero carries a fixed positive amount of the mean by (5).

### The accuracy of on-off signaling

We first prove (2), including the scalar estimates needed in (1). Take $m$ small. For a binary law with masses $1-m/a,m/a$ at $0,a$, write $Q^0$ for its output,
$$
 b_0=-\log(1-mh(a)),\quad T=\log(a/m)+a-b_0,\quad
 \lambda_0=Th(a)-1,\qquad B=a\exp(1+\lambda_0).
$$
For $j\ge1$ its log moments are $g^0_j=g^0_0+j\log a-T$. Consequently its information is $I_0=b_0+\lambda_0m$ and its dual slack satisfies
$$
 G(x)=\frac{b_0+\lambda_0 x-D(P_x\|Q^0)}x
 =\log(B/x)-Th(x)=\log(a/x)+T(h(a)-h(x)).
 \tag{6}
$$
Choose $a\in[1/L,3/L]$ solving $-Ta h'(a)=1$. Existence follows by continuity since $T/L\to1$ uniformly there and $h'(0)=-1/2$. Then
$$
 a\sim 2/L,\quad Ta/2=1+O(1/L),\quad
 \lambda_0=L-\log L+\log2-2+o(1),\quad
 B\sim 4/(emL^2).
 \tag{7}
$$
Here $Th(a)=T-1+O(1/L)$ and $b_0/m\to1$.

For every fixed $0<\delta<1/2$, $G(x)\ge0$ through $x=(1-\delta)B$ for sufficiently small $m$. Indeed $xG'(x)=-1+T w(x)$ with $w(x)=(1-(1+x)e^{-x})/x$. The derivative of $w$ has sign $(1+x+x^2)e^{-x}-1$, which changes once from positive to negative since the derivative of the first term is $x(1-x)e^{-x}$. Thus $a$ is the first stationary point, a minimum with value zero, followed by just one maximum. At the right endpoint $G\to-\log(1-\delta)>0$. This also shows $C_2=I_0$ for small $m$. All smaller-than-cutoff pulses satisfy the dual bound, while for larger pulses the input entropy is at most $H_2(m/((1-\delta)B))=o(m)$.

Put $z=\exp(-(1-2\delta)\lambda_0 B)$ and $V(j)=2^{-j-1}$. Use unnormalized weights $Q^0+zV$, writing $D(P\|W)=E_P\log(P/W)$ also for weights. Beyond the cutoff,
$$
 D(P_x\|Q^0+zV)\le-\log z+(1+x)\log2\le b_0+\lambda_0 x
$$
by (7). Below it use (6). Normalizing costs $\log(1+z)$, proving the upper bound in (2). In addition the identity for mean divergence to this reference gives
$$
 D\left(Q\,\middle\|\,\frac{Q^0+zV}{1+z}\right)\le\log(1+z).
 \tag{8}
$$

For the reverse inequality take $x=(1+\delta)B$ and $\epsilon=\exp(-(1+\delta)\lambda_0 x)$. Add mass $\epsilon$ there, subtract $\epsilon x/a$ at $a$, and put the balance at zero. This preserves the mean and is feasible by (7). For the perturbed output $Q'$ the increase in information is
$$
 -\epsilon xG(x)-D(Q'\|Q^0).
$$
The first term is asymptotic to $\epsilon x\log(1+\delta)$. To bound the second put $U=Q'-\epsilon P_x$. Since $Q^0(0)\to1$ and $Q^0\ge (m/a)P_a$, we have $|U/Q^0-1|\le r=O(\epsilon x/m)$. Using $\log t\le t-1$ and summing,
$$
 \sum_j U(j)\log(Q'(j)/Q^0(j))
 \le -\epsilon+r^2+\epsilon(1+r).
$$
The remaining term is at most $\epsilon[r+\log 2+E_{P_x}(\log(\epsilon P_x(Y)/Q^0(Y)))_+]$, with positive part taken inside the expectation. For $Y\ge1$ that log ratio is
$$
 -(1+\delta)\lambda_0 x-x+Y\log(x/a)+T+b_0.
$$
It is negative up to $(1+\delta/2)x$ for small $m$ since $\log(x/a)=1+\lambda_0+\log(1+\delta)$. At zero it is negative too. The remaining expectation is $o(x)$ by the Poisson Chernoff bound and Cauchy-Schwarz since $\lambda_0=O(\log x)$. Thus $D(Q'\|Q^0)=o(\epsilon x)$. Taking logarithms, using $mL\lambda_0 B\to4/e$ and letting $\delta\downarrow0$ proves (2). In particular $C(m)/m=L-\log L+\log2-1+o(1)$.

### Location and moments of the scalar input

Call an error negligible here if it is $O(m^r)$ for every fixed $r>0$. Fix $\delta=1/4$ in (8). Pinsker gives negligible errors in $g_j-g^0_j$ for $j=0,1,2$ since the corresponding probabilities are at least of order $m/L$. Also $\lambda-\lambda_0$ is negligible. Indeed varying the mean $s$ of the binary input with the same $a$ gives
$$
 C(s)\ge b_0+\lambda_0 s-D(Q_s^0\|Q^0)
 \ge b_0+\lambda_0 s-O((s-m)^2/m)
$$
for $|s-m|<m/2$. The divergence reduces to the Bernoulli divergence for a positive count and is bounded by chi-square. Compare with the supporting line at $m$ using $C(m)\le I_0+z$ and $s=m\pm\sqrt z$.

By convexity, $g_j\ge g_1+(j-1)(g_2-g_1)$ for $j\ge1$. The binary sequence is exactly affine there. Since $b+g_0\ge0$, this gives, **uniformly in all $x>0$**,
$$
 F(x)/x\ge G(x)-\eta_m,\qquad \eta_m\ge0\ \text{negligible}.
 \tag{9}
$$
In fact use $g_j-g_0$ in (3) and $E_{P_x}Y=x$. For any fixed $D>0$, $G$ is increasing from $a$ through $D$ for small $m$, by the derivative test above. On $[a/2,2a]$, $G''=1/x^2-Th''(x)\ge1/(5a^2)$ since $h(x)=\int_0^1e^{-tx}dt$. Outside this interval up to $D$ the slack is therefore bounded below by a positive constant. By (9), almost surely every positive input up to $D$ lies within a negligible relative error of $a$. Taking $D$ arbitrarily large and applying (5) above $D$ gives for every fixed integer $r\ge1$
$$
 E X^r=ma^{r-1}(1+\text{negligible error}).
 \tag{10}
$$
Precisely, for any desired power of $m$ take the integer $D$ sufficiently large using $\lambda/L\to1$, and use $E X=m$ on subtracting that tail.

Set $\ell=1+\max(0,L)$. On $0<m\le M$ for fixed $M$, (3)–(10) imply
$$
 0\le\Delta^2g_j\le K\ell(1+j^2),\quad
 E X^r\le K_r m/\ell^{r-1},\qquad
 \Delta^2g_0=T+\text{negligible error}\quad(m\downarrow0).
 \tag{11}
$$
Here and below constants may depend on $M$. The difference bound uses $g_j\le\log j!$ and the affine lower bound through $g_0,g_1$. We also have $\lambda\ge c_M\ell$ with $c_M>0$.

### Exact comparison on the count slice

The order given counts is uniform, so we work with multinomial counts. Write $W_{\mathbf x}$ for their law when the probabilities are $x_i/n$, $\sum_i x_i=n$. For independent counts with law $Q$ on each coordinate let $N$ be the total and $Q_n$ their conditional law on $N=n$. Let $p_s(n)=P_s(n)$ and
$$
 A=\Pr(N=n)/p_n(n)=E[p_S(n)/p_n(n)]\le1,\quad S=\sum_{i=1}^k X_i
$$
for independent optimal scalar inputs. The last inequality holds since $p_s(n)$ is maximized at $n$. Write $B_x=\mathrm{Bin}(n,x/n)$ for $0\le x\le n$ and define
$$
 J(x)=E_{P_x}g_Y-E_{B_x}g_Y .
$$
As $W_{\mathbf x}$ is the product of $P_{x_i}$ divided by $p_n(n)$ on the slice, and linear terms in the counts have unchanged expectations,
$$
 D(W_{\mathbf x}\|Q_n)=kC(m)+\log A+\sum_i(J(x_i)-F(x_i)).
 \tag{12}
$$

For $n\ge2$ we have
$$
 0\le J(x)\le K'\ell x^2(1+x^2)/n,\qquad
 \left|J(x)-\frac{x^2}{2n}\Delta^2g_0\right|\le K'\ell x^3/n\quad(0\le x\le1).
 \tag{13}
$$
Replace the $n$ independent Bernoulli summands one at a time by Poissons of mean $p=x/n$. Given the sum $v$ of the others the change equals
$$
 E_{Z\sim P_p}\sum_{j=0}^{Z-2}(Z-1-j)\Delta^2g_{v+j}.
$$
This follows by subtracting the common affine part at $v,v+1$. The expected total weight is $p^2/2$. Bounding by (11) uses $E v^2\le x+x^2$ and $E[Z^4;Z\ge2]=O(p^2)$ for $p\le1$. For $x\le1$ the terms with $v\ne0$ cost $O(\ell xp^2)$ per replacement and those with $Z\ge3$ cost $O(\ell p^3)$, also for the constant difference $\Delta^2g_0$. This proves (13).

### Lower bound by conditioning the prior

Use the independent scalar inputs reweighted by
$$
 \mathbf1_{\mathcal E}\,p_S(n)/p_n(n),\qquad
 \mathcal E=\{n/2\le S\le2n\},
$$
and normalized by the expectation $A_0$ of this weight. Use $\mathbf x=n\mathbf X/S$ as multinomial means. Denote weighted expectation by $E_0$. We have $A_0\ge c>0$ uniformly for $0<m\le M$ and large $n$, and $1-A_0=O(1/\ell)$. Indeed $\operatorname{Var}S=O(n/\ell)$ by (11). On $\mathcal E$ the log ratio of the Poisson probabilities is bounded below by $-K(S-n)^2/n$ by Taylor's theorem. Chebyshev on $|S-n|\le K_1\sqrt n$ for large fixed $K_1$ gives the positive lower bound, and $1-e^{-u}\le u$ gives the error bound including the discarded event.

The resulting output mixture is bounded pointwise by $(A/A_0)Q_n$ because without restriction to $\mathcal E$ this construction gives exactly $Q_n$. Subtract its divergence to $Q_n$ from the average of (12). Mutual information lower bounds redundancy by averaging the risk to any code, so
$$
 R(n,k)\ge kC(m)+\log A_0+E_0\sum_i(J(x_i)-F(x_i)).
 \tag{14}
$$
On $\mathcal E$, $F(X_i)=0$ almost surely, with zero derivative at positive contacts. By (4), (11) and Taylor along the segment from $X_i$ to $x_i$,
$$
 \sum_i F(x_i)\le K\ell\,\frac{(S-n)^2}{n^2}
           \sum_i(X_i^2+X_i^4).
$$
Zeros stay zero. The weighted expectation is $O(1/\ell)$ since $E(S-n)^4=O(n^2/\ell^2)$ and $E(\sum_i(X_i^2+X_i^4))^2=O(n^2/\ell^2)$ by independence and (11) up to order eight. In the first estimate expand the centered fourth moment into fourth moments and pairings. This proves the required lower bound for compact mean intervals.

For $m\downarrow0$ put $U=\sum_i X_i^2$. By (10), $EU=na(1+\text{negligible error})$ and $\operatorname{Var} U=O(n/\ell^3)$. Thus
$$
 E_0\sum_i x_i^2=na\big(1+O((n\ell)^{-1/2}+1/\ell)\big).
$$
Indeed on $\mathcal E$ the multiplier $(n/S)^2$ is bounded and differs from one by $O(|S-n|/n)$, and the weighting density is bounded. Also $E_0\sum_i x_i^3=O(n/\ell^2)$. The lower estimate $J(x)\ge x^2\Delta^2g_0/(2n)-K'\ell x^3/n$ extends to $x>1$ by nonnegativity with a larger constant. Therefore (7), (11), (13) and (14) give the lower half of (1), using $(n\ell)^{-1/2}\le (1/n+1/\ell)/2$.

### Uniform converse

First consider a fixed interval $0<x\le D$ for small $m$. We show that
$$
 \sup_{0<x\le D}\frac{n(J(x)-F(x))}{x}\le 1+O(1/L+1/n).
 \tag{15}
$$
For $x\le H a$ with $H$ fixed and large, put $u=x/a$. Equations (7), (11), (13) give $nJ(x)/x\le u+O_H(1/L)$. The function $G(au)$ has second derivative at least $1/(2H^2)$ on $(0,H]$ for small $m$ and vanishes with its derivative at one. Thus $F(x)/x\ge (u-1)^2/(4H^2)-\eta_m$ by (9). **One cannot multiply the negligible error by unrestricted $n$**. Instead, for $|u-1|\le1/L$ just use $F\ge0$. Elsewhere absorb the negligible term into half the quadratic and maximize $u-n(u-1)^2/(8H^2)$.

On $Ha\le x\le D$, $G(x)\ge c_D L x$ for sufficiently large $H$. Indeed $h(a)-h(x)\ge(-h'(D))(x-a)$ and $Ta\to2$, so the linear term dominates $\log(x/a)$ in (6). Hence (9) absorbs $J(x)/x=O_D(Lx/n)$ for large $n$. This proves (15).

We now modify the product weights before restricting to the slice. This step prevents an exceptional large $x_i$ from spoiling the converse. Write
$$
 W(j)=Q(j)e^{v(j)}+(m/n^2)V(j).
$$
Here use $V(j)=(1-e^{-s})e^{-sj}$ with $0<s<c_M/2$ in place of the earlier geometric law. Choose $D\ge1$ sufficiently large depending only on $M$ and set $D_n=D(1+\log n/\ell)$. For $x\ge D_n$, $x\le n$, the floor alone gives
$$
 E_{B_x}\log(P_x(Y)/W(Y))\le \log(n^2/m)-\log(1-e^{-s})+sx\le b+\lambda x
$$
using $\log P_x(Y)\le0$ and $\lambda\ge c_M\ell$.

If $\ell>\log n$, take $v=0$. All remaining $x$ lie below $2D$, covered by (15). Otherwise put, with $(j)_r=j(j-1)\cdots(j-r+1)$,
$$
 v(j)=K_2\ell\,((j)_3+(j)_4)\mathbf1_{\{j\le(\log n)^2\}}/n .
$$
For $1\le x\le D_n$, $E_{B_x}v\ge J(x)$ with $K_2$ large enough. Indeed the untruncated factorial moments are $(n)_r(x/n)^r$, and the fraction lost by truncation is a binomial upper tail at $(\log n)^2-r$ with $n-r$ trials and mean at most $D_n=O(\log n)$, hence uniformly $o(1)$. Now use (13). For $x\le1$ use (15) at small means and $J(x)\le Kx/n$ on compact mean ranges. At zero $F\ge0$ and $J=0$.

It remains to bound normalization. Since $\sup v=o(1)$ and $E_Q (Y)_r=EX^r$, (11) gives
$$
 d=\sum_j(W(j)-Q(j))=O(m/(n\ell)+m/n^2).
$$
The total weight on the slice divided by $p_n(n)$ is at most $1+O(kd)$. To see this, expand the product in $Q$ and $W-Q$. The all-$Q$ term gives $A\le1$. The added factors shift the required count total, so we need a bound valid at every atom.

For terms with $r\le k/2$ added factors, the remaining $k-r$ counts have maximum atom $O(1/\sqrt n)$ uniformly over all totals. Their mixing intensity has expectation at least $n/2$ and variance $O(n)$, so it is below $n/4$ with probability $O(1/n)$ and otherwise the Poisson maximum atom bound follows from Stirling. Since $p_n(n)\asymp n^{-1/2}$ these terms with $r\ge1$ contribute at most $O((1+d)^k-1)=O(kd)$ in total. For $r>k/2$ use the crude bound $O(\sqrt n)\sum_{r>k/2}(kd)^r/r!=O(kd)$ since $k\ge n/M$ and $kd$ is bounded. This proves the normalization bound.

Use the normalized slice as code. Its risk is the sum of $E_{B_{x_i}}\log(P_{x_i}/W)$ plus the log of the normalization ratio just bounded. For each coordinate the expectation is at most $b+\lambda x_i+J(x_i)-F(x_i)-E_{B_{x_i}}v$ by (3), and we also have the large-$x$ bound from the floor. Summing using $\sum x_i=n$ proves Claims 1 and 2. Claim 3's threshold follows by taking logs of $k(C-C_2)$.

### Finite evaluation of the scalar formula

For rational $m=n/k$ one can compute $kC(m)$ to any prescribed absolute accuracy. First merge outputs $Y\ge J$ into one symbol. The loss for any prior is at most $p\log(e(1+m/p))$ with $p=m/J<1$, by Markov and the conditional entropy bound for geometric laws (the function of $p$ is increasing). On the resulting alphabet round inputs down to mesh $\gamma$ below $D$ and send inputs above $D$ to zero. This preserves feasibility. The mean total variation change is at most $u=\gamma+m/D$ by Poisson coupling. The information change is at most $2(H_2(u)+u\log(J+1))$ for $u<1/2$ by coupling each entropy and conditioning on disagreement. The input label before rounding gives exactly the same information through the rounded channel as its rounded value. Finally round the nonzero grid probabilities down to multiples of $1/N$ and place the remainder at zero. If the grid has $q$ points and $v=q/N<1/2$, this changes information by at most $H_2(v)+2v\log(J+1)$ by the same bound on output entropy and linearity of conditional entropy. Enumerate feasible rounded priors and evaluate the finite sums with successively tighter bounds on exponentials and logs. Taking the three errors and arithmetic tolerance each below a quarter of the target divided by $k$ suffices. This is a termination argument with no claim of efficiency.

### Independent finite bounds

Here $k=d\,2^j$, $a=n/d$, $w=j\log2$ and $T=w+a-b_0$ as in (6). We **do not** solve a stationary equation. Let $h_n(x)=(1-(1-x/n)^n)/x$ and $h_\infty=h$. With the same on-off output $Q^0$ as above, for $s=n,\infty$ set
$$
 E_s(x)=\log(x/a)+T(h_s(x)-h(a)).
$$
Then
$$
 R(n,k)\le kI_0+n\sup_{0<x\le n} E_n(x),\qquad
 kI_0\le kC(m)\le kI_0+n\sup_{0<x\le n} E_\infty(x)+1/k.
 \tag{16}
$$
For the first use the conditional product code with $Q^0$ in (12), whose normalization ratio is at most one. Direct substitution gives $E_{B_x}\log(P_x/Q^0)=b_0+\lambda_0 x+xE_n(x)$. For the second use $Q^0+k^{-2}2^{-y-1}$ as weights. For $x\ge n$ the floor bounds divergence by $2\log k+(1+x)\log2\le \lambda_0 x$ as checked at $n$ with slope $\lambda_0>1$. Elsewhere use (6). The supremum for $s=\infty$ is nonnegative at $a$, and normalization costs at most $1/k$ after multiplication.

For $x\ge1/10$ both $E_s$ are negative by monotonicity of $h_s$, $h\le h_n$, $\log d<30$ and the check at $1/10$. For $0<x\le1/10$, set $u=x/a$, $t=-Ta h_s'(a)$. Both $h_s''\le1/3$ by integrating $(1-zx/n)^{n-1}$ or $e^{-zx}$ over $0\le z\le1$. By Taylor and $u-1-\log u\ge (u-1)^2/(2\max(1,u))$ (integrate the derivative),
$$
 E_s(x)-E_s(a)\le(1-t)(u-1)
 -\left(\frac1{2\max(1,u)}-\frac{Ta^2}6\right)(u-1)^2 .
$$
The checks $|1-t|<1/20$ and $Ta/60<1/20$ make this nonpositive for $u>2$ and at most $5(1-t)^2/4$ for $u\le2$ by completing the square. For the latter, $Ta^2/6\le1/20$ since $a<1/100$.

For the lower bound on $R$, take a uniformly random $d$-subset of the alphabet and sample uniformly within it. Given the observed $J$ distinct letters the posterior is uniform on the subsets containing them. Hence
$$
 R(n,k)\ge E\log\frac{(k)_J}{(d)_J}
 \ge w\,EJ+\frac{(EJ)(EJ-1)}{2d}-n^2/k.
$$
Use $\log(1-i/k)\ge-2i/k$ and $-\log(1-i/d)\ge i/d$, then Jensen. Four terms of inclusion-exclusion lower bound $EJ=d(1-(1-1/d)^n)$.

## Verification

Run from the repository root with Python 3 assertions enabled.

```sh
python3 attempts/universal-redundancy-envelope-classes/code/sparse_redundancy.py
```

The [checker](code/sparse_redundancy.py) uses fractions only. It encloses $h_s$ and $-h_s'$ by adjacent alternating sums at $a$ and $1/10$, and $\log2$ by the series for $2\operatorname{atanh}(1/3)$ with a geometric remainder. For these parameters $m,b_0,1/k<10^{-30}$ and $b_0/m\le h(a)+10^{-30}$ by the log series and $j\ge1000$. Substitution in (16) and the subset bound gave the following intervals in nats.

| $n$ | $d$ | $j$ | lower bound on $R-kC$ | upper bound |
|---|---|---|---|---|
| 100 | 50000 | 1445 | 0.99 | 1.02 |
| 1000 | 5000000 | 14429 | 0.999 | 1.002 |
| 10000 | 500000000 | 144271 | 0.9999 | 1.0002 |

These examples use extremely large alphabets so the global binary comparison can be checked on a short interval relative to $B$. The finite bounds do not prove the limits. The proofs above are informal and await independent review. At proportional alphabet sizes I have not identified the bounded remainder through $o(1)$. The threshold argument also leaves a transition region when $mL\log k\to4/e$.

## Dead ends

A direct Poisson substitution misses the entire constant in (1). For typical nonzero inputs $x\sim2/L$, the change per coordinate is only about $x^2L/(2n)$, but the number of such coordinates is about $nL/2$. Summing a cruder total variation error loses this effect. A second trap is using just the binary law for all $k/n\to\infty$. Its dual slack turns negative near $B$ and even the exponentially small scalar loss can survive multiplication by $k$. Finally (9) alone would incur an error of order $n\eta_m$. Keeping the exact scalar slack near the contact in (15) avoids any upper restriction on $n$ as a function of $L$.

## References

In addition to the two attempts linked above, I searched for “average minimax redundancy large alphabets Poisson”, “multinomial channel capacity asymptotics large alphabet”, “frequency-based channels sparse sampling”, “Poisson channel low power third-order constant” and “on-off optimal direct detection”, including 2025–26 results. I checked the following primary texts.

- W. Szpankowski and M. J. Weinberger, [Minimax Pointwise Redundancy for Memoryless Models Over Large Alphabets](https://www.cs.purdue.edu/homes/spa/papers/sw11-tit.pdf), IEEE Transactions on Information Theory, 2012, Theorem 1, treats the pointwise criterion in all three growth regimes.
- J. Tang, [Bounding the Capacity of the Multinomial Channel Using KL Divergence Covering and Packing](https://web.mit.edu/jstang/www/papers/multinomial_isit2025.pdf), ISIT 2025, (1) and Theorems 1–2. This is the expected redundancy problem. For $k$ proportional to $n$ the displayed bounds do not squeeze the rate to a single constant. Here the block uncertainty is bounded.
- L. Wang and G. W. Wornell, [A Refined Analysis of the Poisson Channel in the High-Photon-Efficiency Regime](https://arxiv.org/pdf/1401.5767), v2, Theorem 1, gives $C(m)/m=L-\log L+O(1)$ at zero dark current.
- H. W. Chung, S. Guha and L. Zheng, [On capacity of optical communications over a lossy bosonic channel with a receiver employing the most general coherent electro-optic feedback control](https://arxiv.org/pdf/1610.07578), Lemma 3 and Appendix C, identify the on-off scale $a\sim2/L$ and the same two displayed terms. I use this comparison in the asymptotic sense. M. Cheraghchi and J. Ribeiro, [Structural Results and Improved Upper Bounds on the Capacity of the Discrete-Time Poisson Channel](https://arxiv.org/pdf/1801.02745), Theorem 13, give unbounded support under the average-only constraint.

The proposed advances are the bounded block error at proportional sizes, the one-nat correction at superlinear sizes and the logarithmic equivalent (2) quantifying the cost of discarding all higher pulses. I found none of these in the texts checked. This search does not establish priority.
