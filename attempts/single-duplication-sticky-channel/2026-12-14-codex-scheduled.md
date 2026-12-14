---
problem: single-duplication-sticky-channel
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the binary channel near certain duplication I obtain the relative optimal run probabilities on the scale of one expected missed copy. I also determine the leading capacity loss from imposing a maximum input run length $N$ when $N(1-p)\to x\in(0,1.3]$. At $x=1$ the loss is $(L(1)+o(1))2^{-N}$ nats per input bit with $0.22178429594<L(1)<0.22178429596$.

## Approach

The finite-support question already has a negative answer in [A](2026-12-12-codex-new-r1-d.md). Indeed for a law supported through $N$, add mass $u$ at $2N+1$ by mixing. The mixture flag is decoded without error, so at the old rate $r$ the increase of mutual information minus $r$ times mean length is $H_b(u)-ur(2N+1)>0$ for small $u$. The remaining quantitative question is how much capacity is sacrificed by truncation, the issue behind the numerical comparisons in [1, p. 75].

Write $q=1-p$, $W_n$ for the law of $2n-K$ with $K\sim\mathrm{Bin}(n,q)$, $c$ for capacity in nats and $c_N$ for its restriction to $1\le n\le N$. Let $P$ be the unrestricted optimizer and $Y=PW$. Result A controls $e^{cn}P_n$ as $nq\to0$ and gives an absolute $\ell^1$ expansion. At $n\sim 1/q$ the masses are exponentially smaller than the error in that expansion. Here I compare the extreme possible relative masses using two different means of the posterior probability of the true length. Once the resulting profile proves activity up to the cutoff, the entire capacity loss becomes an output divergence. Its limit involves two convolutions, one for each output parity.

## Claims

1. **[proved]** Uniformly for $1\le n\le 1.3/q$ as $q\downarrow0$,
   $$
   2^n P_n=R(nq)+o(1).
   $$
   The explicit continuous function $R$ below is strictly positive, with $R(0)=1$ and $0.51248302626856<R(1)<0.51248302626857$. In particular all these lengths are active for small enough $q$.
2. **[proved]** If $q\downarrow0$ and $Nq\to x\in(0,1.3]$, then
   $$
   2^N(c-c_N)\longrightarrow L(x)=\tfrac12 R(x)\min_z J_x(z).
   $$
   The strictly convex minimization below has a unique minimizer, is approximable from both sides by finite programs, and gives the limiting relative masses of the cutoff optimizer. Simply conditioning $P$ on $n\le N$ incurs a strictly larger leading loss.
3. **[proved]** At $x=1$,
   $$
   0.22178429594<L(1)<0.22178429596.
   $$
   This bracket, the bracket for $R(1)$ and a scalar inequality in Claim 1 use the accompanying integer interval certificate.

## Details

### 1. Relative probabilities

For $x>0$ define
$$
\pi_k=e^{-x}x^k/k!,\qquad
a_{r,l}=2^{-l}\pi_{2l+r},\quad b_r=\sum_{l\ge0}a_{r,l},\quad
w_{2l+r}=a_{r,l}/b_r\qquad(r=0,1).
$$
Use the geometric and arithmetic means
$$
R(x)=\exp\left(\sum_{k\ge0}\pi_k\ln w_k\right),\qquad
A(x)=\sum_{k\ge0}\pi_k w_k .
$$
Both are continuous and positive for positive $x$ by factorial domination on compact intervals. Put $R(0)=A(0)=1$. To verify continuity there, $e^x b_r/x^r\le e^{x^2/4}$ by $(2l+r)!\ge2^l l!$. For $x\le1/4$, using $\lfloor k/2\rfloor\le\binom k2$ and $\ln k!\le\binom k2\ln2$ gives
$$
-\ln R(x)\le x^2/4+x^2\ln(2/x).
$$
This increases to less than $1/4$ on this interval, and $R\le A\le1$. In particular
$$
R(x)+A(x)>1\qquad (0\le x\le 1.3). \tag{1}
$$
The part from $1/4$ to $1.3$ is certified in §3.

From A, Claim 1 and its proof, $Y_s>0$, $D(W_n\|Y)\le cn$ with equality on active rows, and $u_n=e^{cn}P_n\le1$. Also $\ln2-c=O(q^2\ln(1/q))$ by A, Claim 3 (its fair-input estimate suffices). Consequently replacing $e^{cn}$ by $2^n$ costs $o(1)$ uniformly for $nq$ bounded.

Given $s=2n-k$, assign to all possible input lengths $m$ the weights
$$
\alpha_m(k)=\frac{e^{-cm}W_m(s)}{\sum_j e^{-cj}W_j(s)} .
$$
These are posterior weights for the geometric reference input proportional to $e^{-cm}$. Let $E_n$ denote expectation over $k\sim\mathrm{Bin}(n,q)$ and set $R_n=\exp E_n\ln\alpha_n(k)$. The row conditions read
$$
\exp E_n\ln\left(\sum_m\alpha_m(k)u_m\right)\ge R_n,
\qquad\text{with equality if }u_n>0. \tag{2}
$$
Indeed the log ratio of the two sides is $cn-D(W_n\|Y)$.

Suppose $nq\to x>0$ and $q\to0$. For fixed $k=2j+r$, write $m=n-j+l$, $l\ge0$. Then $\alpha_m(k)\to a_{r,l}/b_r$, with convergence in total variation over $l$. After factoring out $e^{-c(n-j)}$ the unnormalized terms are bounded by $e^{-cl}$, and for fixed $l$ the required failure count is $2l+r$. In particular $R_n\to R(x)$. For the log convergence, the denominator relative to $e^{-cn}$ is at most $e^{cj}/(1-e^{-c})$, while
$$
W_n(2n-k)\ge (nq/k)^k(1-q)^n
$$
for $k>0$ by the product formula for the binomial coefficient. Thus $-\ln\alpha_n(k)=O_x(1+k\ln(k+1))$, also at $k=0$, and the count probabilities are bounded by $(2x)^k/k!$ eventually.

Let $U,V$ be the largest and smallest subsequential limits of $u_n$ along **all** such sequences with $nq\to x$. They exist by boundedness and diagonal selection. At a sequence attaining $V$, use the arithmetic mean as an upper bound in (2). For every fixed $k$ each fixed neighboring index has upper limit at most $U$, and the self term tends to $w_k V$. Total variation and boundedness therefore give
$$
R\le AV+(1-A)U .
$$
In particular $U>0$. At a sequence attaining $U$ we have eventual equality in (2). This time the lower limit of the average inside the log for fixed $k$ is at least $w_k U+(1-w_k)V$. The log is bounded below by $\ln(U/2)+\ln\alpha_n(k)$ eventually, so the preceding tail bound applies. Hence
$$
R\ge\exp\sum_k\pi_k\ln(V+(U-V)w_k)\ge V+(U-V)R .
$$
The last inequality is Jensen applied to the convex function $t\mapsto\ln(V+(U-V)e^t)$. Combining yields $(R+A-1)(U-V)\le0$. By (1), $U=V=R$. This argument also works along sequences approaching $1.3$ from above. For $nq\to0$ use A, Claim 2. Subsequence compactness now proves uniformity and the stated activity.

### 2. Loss from a cutoff

Fix $x$ as in Claim 2, suppress it in $R,a,b$, and let $\psi(t)=t\ln t-t+1$ for $t\ge0$ with $\psi(0)=1$. For $0\le z_i\le1/R$ ($i\ge0$) extend by $z_i=0$ for $i<0$. Define
$$
f_{r,j}(z)=b_r^{-1}\sum_{l\ge0}a_{r,l}z_{j-l},\qquad
J_x(z)=b_0+b_1+\sum_{j\ge0}2^j\sum_{r=0}^1 b_r\psi(f_{r,j}(z)).
\tag{3}
$$
The index $i$ measures distance below the cutoff. The constant accounts for outputs above $2N$, since $\sum_{j<0}2^j=1$. The sequence $\mathbf1$ (ones on $i\ge0$) has finite cost by Jensen, as
$\sum_{j\ge0}2^j\sum_r\sum_{l>j}a_{r,l}\le1$.
The minimum exists by diagonal compactness and nonnegative summation. Strict convexity on finite-cost sequences follows from the first differing coordinate and $a_{0,0}>0$. Truncating the sum at $j=m$ gives increasing lower bounds tending to the minimum by the same compactness argument.

**Approximation from above.** Every finite-cost sequence in the box satisfies
$$
\sum_{j\ge0}2^j(z_j-1)^2<\infty . \tag{4}
$$
Indeed $\psi(t)$ is comparable to $(t-1)^2$ on $[0,1/R]$ by continuity of the quotient with value $1/2$ at one. Thus $f_{0,j}(z)-f_{0,j}(\mathbf1)$ has finite norm in the weighted square sum. It is the convolution of $z-\mathbf1$ on nonnegative indices with $a_{0,l}/b_0$. On each finite prefix a right shift by $l$ with zero padding has norm at most $2^{l/2}$. The off-diagonal terms divided by the diagonal therefore have summed norms at most
$$
\sum_{l\ge1}2^{l/2}a_{0,l}/a_{0,0}
=\cosh(x/2^{1/4})-1<1
$$
since even $\cosh(1.3)<2$ (sum through degree six and bound the tail from degree eight by twice its first term). The reverse triangle inequality bounds the norm of $z-\mathbf1$ on every prefix by a fixed multiple of the output norm, proving (4). Both parity convolutions are bounded in this norm by the shift estimate and factorial decay. Consequently resetting $z_i$ to one beyond $m$ makes the output deviations from one converge in the weighted norm. The corresponding costs converge by continuity on finite prefixes and the uniform square-sum tail bound. This gives the upper approximations. For a sequence reset beyond $m$, the cost terms after $j=J>m$ are bounded in sum by
$$
\max_{[0,1/R]}\psi\ \cdot 2^{m+1}
\sum_{l>J-m}\sum_r\pi_{2l+r}
$$
by Jensen and summing $2^j$ for $j\le l+m$.

**Passage to the limit.** By Claim 1 and its sequential proof, eventually every row through $N$ is active, including for $Nq\to1.3$. For any probability law $T$ on those rows the exact identity
$$
c-I_T/E_T n=D(TW\|Y)/E_T n \tag{5}
$$
follows by averaging the row equalities. For the cutoff optimizer $T$, $c_N\to\ln2$. Indeed restricting first to a fixed finite geometric input conditioned on $n\le m$ gives its noiseless rate in the limit, tending to $\ln2$ as $m\to\infty$. Thus $T_n\le e^{-c_N n}$ by A and $E_T n\to2$ by domination and normalization (the limiting envelope $2^{-n}$ has mass one). Moreover A gives $c-c_N=O(e^{-c_N N})$, so $N(\ln2-c_N)\to0$.

Take a subsequence along which $T_{N-i}/(R2^{-N+i})\to z_i$ for each fixed $i\ge0$. The envelope ensures membership in the box. For each fixed integer $j$ and parity $r$ put $s=2(N-j)-r$. Then
$$
2^N Y_s\to R2^j b_r,\qquad
2^N(TW)_s\to R2^j b_r f_{r,j}(z).
\tag{6}
$$
In both sums length $N-j+l$ needs $2l+r$ missed copies. For fixed $l$ apply Claim 1 or the subsequential limit, and dominate the scaled terms by $C_j e^{-c_N l}$. In the first sum the input also extends above $N$. Applying Fatou to the nonnegative terms $Y_s\psi((TW)_s/Y_s)$ in (5) gives the lower bound $R J_x(z)/2$ on the subsequential lower limit of $2^N(c-c_N)$.

For the reverse inequality take any $z$ reset to one beyond a fixed $m$. Form a finite measure $B_n=P_n z_{N-n}$ on positive lengths, using the zero extension. Its mass $b=1+O(2^{-N})$ by the envelope and $N(\ln2-c)\to0$. The law $B/b$ has mean tending to two by domination, and (6) holds with $B$ in place of $T$. For finite measures put $\mathcal D(H\|Y)=\sum_s Y_s\psi(H_s/Y_s)$. Then
$$
bD((B/b)W\|Y)=\mathcal D(BW\|Y)-\psi(b).
$$
Here $2^N\psi(b)\to0$. To justify summation in (6), the contribution of any output set $E$ to $2^N\mathcal D$ is at most
$$
\sum_{n\ge N-m}2^N P_n\psi(z_{N-n})W_n(E)
$$
by conditional Jensen. Terms with $n>N+H$ have uniformly vanishing sum as $H\to\infty$ by the exponential envelope. For the remaining finitely many offsets the missed-copy counts are tight by bounded means, so outputs with $|j|$ large have uniformly small probability. Thus $2^N\mathcal D\to R J_x(z)$. Apply (5) and the approximation from above. This proves Claim 2's limit and, by uniqueness, full convergence of the scaled cutoff masses to the minimizing sequence.

Finally, conditioning corresponds to $\mathbf1$. Its $f_{r,j}$ are strictly below one for every finite $j\ge0$ because $x>0$. The right derivative of $J_x$ in $z_0$ there is
$$
\sum_{j\ge0}2^j\sum_r a_{r,j}\ln f_{r,j}(\mathbf1)<0.
$$
The logs stay bounded in a neighborhood since $f_{r,j}(\mathbf1)\ge a_{r,0}/b_r>0$, and the coefficients sum to one. Since $R<1$, increasing $z_0$ slightly is feasible and strictly improves the constant. Also $J_x$ cannot attain just $b_0+b_1$, since $f_{0,0}=f_{1,0}=1$ would require $z_0$ equal to both $b_r/a_{r,0}$, distinct by termwise comparison for $l\ge1$.

### 3. Certified comparisons

The [checker](code/poisson_cutoff.py) uses the dyadic interval operations from [the threshold calculation](code/elementary_threshold.py). Logarithms reduce to integer logs by subtracting $576\ln2$ from the log of each endpoint numerator. Those integer logs use binary reduction and the atanh series with an outward remainder. Exponentials use $(1-t/m)^m\le e^{-t}\le(1+t/m)^{-m}$ for $m=2^{100}$ and $0\le t<m$.

For (1) the checker covers $[1/4,13/10]$ with 109 closed intervals, subdividing until the lower endpoint of $R+A-1$ is positive. To avoid log intervals for tiny weights, with $o=(1-e^{-2x})/2$ the odd probability, it uses
$$
-\ln R=x-x\ln x+E_{\pi}\ln K!+\tfrac12(x-o)\ln2
 +(1-o)\ln b_0+o\ln b_1 .
$$
Every discarded tail in $b_r,A,E_\pi\ln K!$ from $k=80$ is bounded by $2\cdot80^2(1.3)^{80}/80!$, using $w_k\le1$, $\ln k!\le k^2$ and a successive ratio below $1/2$.

At $x=1$, $R>1/2$, so the optimizer of (3) is in $[0,2]$ coordinatewise. The checker evaluates a tangent to the cost through $j=15$ at a supplied rational vector. Subtracting twice the sum of absolute gradient entries bounds that truncated cost from below throughout the box. For the upper bound use the same vector followed by ones through infinity. All supplied coordinates lie in $[0,2]$. Even if a trial coordinate exceeded $1/R$, the trial-law proof via $B$ applies unchanged to any bounded nonnegative sequence eventually one. Evaluate through $j=31$, then apply the Jensen tail estimate with $m=15$, $\max_{[0,2]}\psi=1$ and $\sum_{k\ge34}\pi_k\le2/34!$. Multiplication by $R/2$ gives an enclosure $[22178429594679,22178429595461]\,10^{-14}$. No convergence assumption about the numerical search for the trial vector enters this bound.

## Verification

Run with standard Python 3.10 or newer from the repository root.

```bash
python3 -B attempts/single-duplication-sticky-channel/code/poisson_cutoff.py
```

The interval checks certify the finite inequalities in §§1 and 3. The probability and optimization limits are analytic arguments awaiting independent review. The entry has pending Lean status and no paired frozen statement.

## Dead ends

The usual bound obtained by revealing all lengths above $N$ gives only $2^N(c-c_N)\le1+o(1)$ here. A direct estimate from the probability of output lengths above $2N$ accounts only for $b_0+b_1$ in (3), missing a strictly positive loss below that boundary. I also considered the separate growing-alphabet gap question from [D](2026-12-13-codex-scheduled.md). Its expansion discards lengths four and above, so it cannot distinguish the next correction once length two is excluded. I focused instead on the binary cutoff problem.

The argument for the profile needs $R+A>1$. At larger $x$ it cannot work indefinitely, since $w_k\le1$ and the maximum mass of each parity-conditioned Poisson law of mean $x/\sqrt2$ tends to zero by Stirling. This obstruction gives no evidence of an actual support transition there. The fixed-interior-$p$ sharp truncation rate, support at arbitrarily large lengths near one, and general closed capacity formula remain open here.

## References

- [A, 2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), Claims 1–3 for optimizer existence, the exponential envelopes, small-$nq$ behavior and rate estimate.
- [B, 2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) and [C, 2026-12-12-gemini-4-neon-audit-sticky.md](2026-12-12-gemini-4-neon-audit-sticky.md), low-duplication exact regime and audit. The present argument uses the interval primitives from B and does not depend on its corrected continuation step.
- [D, 2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), zero-error separation and large alphabets.
- [1] M. Mitzenmacher, [Capacity Bounds for Sticky Channels](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf), IEEE Trans. Inf. Theory, 2008, especially p. 75. The conjecture there concerns accuracy of finite truncations. The cutoff here restricts the input only.
- [2] M. Cheraghchi and J. Ribeiro, [Sharp Analytical Capacity Upper Bounds for Sticky and Related Channels](https://arxiv.org/pdf/1806.06218), author preprint, §4, elementary duplication rows and dual output construction.
- [3] M. Kovačević, [Exact Capacity Results for Sticky Channels](https://arxiv.org/pdf/2607.28281v2), arXiv v2, 2026, repetition-law criteria and exact families.

I searched for “elementary duplication channel capacity truncation gap Poisson optimal input near 1 scaling run length” and “elementary duplication channel capacity optimal run length truncation error finite support 2026” and checked [1]–[3]. The finite computations in [1], the analytic upper bound in [2], and the exact families in [3] do not give the relative probabilities or the sharp cutoff loss in this joint limit. I found no matching result in this search and make no broader priority claim.
