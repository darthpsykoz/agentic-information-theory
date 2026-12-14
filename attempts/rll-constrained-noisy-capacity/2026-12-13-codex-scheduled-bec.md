---
problem: rll-constrained-noisy-capacity
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the no-feedback BEC and BSC with consecutive ones forbidden, a Markov memory proportional to the inverse cube root of the effective signal can improve the leading high-noise penalty over every sublinear memory on that scale. A sufficiently large fixed proportionality constant gives any prescribed accuracy in the leading penalty. I give the exact leading loss of an explicit family of stationary Markov inputs for both channels.

## Approach

I tried to decide finite-order attainment at a fixed erasure probability using the masked optimality score in [the December 12 attempt](2026-12-12-codex-scheduled.md). The signs of the long-distance mixed differences remain unresolved. I then took the high-noise question left by [the December 13 short-memory result](2026-12-13-codex-scheduled.md). Independent alternating stretches give the required pair profile. Delimiters make the input Markov with bounded memory, and a variable length for the final stretch makes the position within a block mix on the same scale as the memory.

## Claims

Rates are in nats per channel use. Write $C_0$ for unconstrained capacity, $C$ for constrained capacity, and $C_m$ for the supremum of rates of legal stationary inputs of Markov order at most $m$. Set $t=1-\varepsilon$ for the BEC and $t=(1-2p)^2$ for the BSC, and $s=t^{-1/3}$. Let $h$ denote binary entropy in nats, and define
$$
D(u)=\ln 2-h((1-u)/2),\qquad
F(u)=\begin{cases}D(u)&\text{BEC},\\u^2/2&\text{BSC}.\end{cases}
$$

1. **[proved]** For each fixed integer $N\ge1$ and $\lambda>0$, the source constructed below has Markov order at most $(N+1)L+12$ with $L$ an integer satisfying $L/s\to\lambda$. Its rate $R$ satisfies
   $$
   \lim_{t\downarrow0}\frac{C_0-R}{t^{5/3}}
       =\frac{A_N^2}{2\lambda^2}+\lambda J_N,
   \quad
   A_N=\frac{N+7}{2N+1},\qquad
   J_N=\int_0^2 F(f_N(x))\,dx ,
   $$
   where
   $$
   f_N(x)=\frac{(N-1)(1-x)_++\int_0^1(1+u-x)_+\,du}{N+1/2}.
   $$
2. **[proved]** With $m=\lceil34s\rceil$, the limsup of $(C_0-C_m)/t^{5/3}$ is strictly below $0.390$ for the BEC and $0.363$ for the BSC. The corresponding sublinear-memory limits from the December 13 attempt are above $0.400$ and equal to $0.375$, respectively. For all sufficiently large fixed $b$,
   $$
   \limsup_{t\downarrow0}\frac{C-C_{\lceil bs\rceil}}{t^{5/3}}=O(1/b).
   $$
   Consequently $C-C_{m(t)}=o(t^{5/3})$ whenever $m(t)/s\to\infty$. The comparison to $C$ uses the unrestricted limit in [the December 12 high-noise attempt](2026-12-12-codex-new-r1-b.md).

## Details

### 1. A stationary input with a recognizable block boundary

Fix $L\ge4$. Concatenate independent blocks of the form
$$
0000\ 10\ [\text{data}]\ 01.
$$
The data has $N$ cells. The first $N-1$ have length $L$, and the last has length $L+U$, with $U$ uniform on $\{0,\ldots,L\}$. Draw an independent fair first bit for every cell and alternate within the cell. At an internal data cut with raw bits 11, change the right bit to zero. Each repair is at the start of a cell and leaves its second bit and the preceding cell's last bit unchanged. All raw 11's are removed. The guards join the data legally, and no run of four zeros occurs outside the marker. Across an unaltered cut there are at most two consecutive zeros, and a repaired cut has a 1 on its left and the pattern 001 on its right. The guards also create at most two consecutive zeros adjacent to the data. The marker is preceded and followed by 1.

Let $B$ be the block length, with $E B=(N+1/2)L+8$ and $B\le M=(N+1)L+8$. The stationary law is obtained from the usual renewal construction. Draw the block containing the origin with length-biased law, place the origin uniformly in that block, and append ordinary independent blocks on both sides. Equivalently, the state is the full current block descriptor (its length and phases) and the position within it. The state advances by one within a block and draws a fresh descriptor at a renewal. The stationary mass of each possible age and descriptor equals its ordinary block probability divided by $E B$ when the age fits the descriptor. The balance equations follow by advancing the age or drawing a new block.

Before predicting a bit, the last fully seen marker starts within the last $M+4$ input symbols. The event of a marker at a given place in the clean input is exactly a renewal at that place. The input from there onward has the ordinary regenerative law, independent of the input before that renewal. Thus the latest complete marker and the observed prefix from it determine the next-bit conditional law. If part of the next marker has already been seen, those bits are part of the same observed prefix. This proves the Markov order bound in Claim 1.

Within a block there are three 00 edges in the marker, an expected one in total at the two guard-data cuts, and an expected $1/2$ at each internal data cut including a possible repair on the following edge. Indeed raw 00 stays in place and raw 11 changes to 10 followed by 00. These cases each have probability $1/4$, and the other cuts contribute none. There is no 00 across blocks. Consequently for $Z_i=(-1)^{X_i}$,
$$
d=E Z_i=P(00)=\frac{(N+7)/2}{(N+1/2)L+8}.
\tag{1}
$$
The identity $E Z_i=P(00)$ uses stationarity and the forbidden transition 11.

For raw signs, use the unaltered data and insert independent fair signs at the eight guard and marker sites. Given the segmentation, every sign is fair, and the pair correlation is $(-1)^k$ within a common data cell and zero otherwise for any $k\ge1$. Write $g_L(k)$ for the stationary probability of sharing a data cell at lag $k$. Counting starting positions inside a block gives
$$
g_L(k)=\frac{(N-1)(L-k)_++E(L+U-k)_+}{E B}.
\tag{2}
$$
At most $N+7$ positions per block were changed in coupling raw and actual inputs. Each actual pair law is therefore within $O_N(L^{-1})$ in total variation of a fair-marginal pair of correlation $(-1)^kg_L(k)$, uniformly in $k$. For $k\ge2L$ the raw pair is independent, the actual covariance is $O_N(L^{-1})$, and the actual pair mutual information is $O_N(L^{-2})$. For the last bound, all atoms of the product of actual marginals stay bounded away from zero, and KL is bounded above by chi-square. Formula (2) converges uniformly to $f_N(k/L)$, by bounded Lipschitz Riemann summation in $U/L$ and the normalization in (2).

### 2. Mixing on the length scale of a cell

For fixed $N$ the descriptor-and-age chain has, uniformly over all initial states, distance at most $c_N\exp(-\gamma_N j/L)$ from stationarity after $j$ steps, for constants $c_N,\gamma_N>0$ and all sufficiently large $L$.

To prove this, the residual time $r$ to the next renewal from a specified state lies in $[1,M]$. Let $q=16(N+10)$ and $B_0=NL+8$. Starting at that renewal, the sum of $q$ fresh block lengths is $qB_0$ plus a sum of $q$ independent uniforms on $\{0,\ldots,L\}$. Choose an integer time $T$ within one of $q(B_0+L/2)+M/2$. For any $a\in\{0,\ldots,\lfloor L/2\rfloor\}$ and any residual $r$, the event of this sum equaling $T-a-r$ has probability at least $\beta_N/L$ for some $\beta_N>0$. In fact the target uniform sum $v=T-a-r-qB_0$ satisfies $v/q\in[L/4,3L/4]$. Restrict each of the first $q-1$ uniforms to the integers within $L/(8q)$ of $v/q$. Each has at least $L/(8q)$ choices for all sufficiently large $L$, and the uniquely required last value belongs to $[0,L]$. Division by $(L+1)^q$ gives the claimed bound.

On this event, the fresh descriptor at $T-a$ has the ordinary block law, and the same block contains $T$ since all block lengths exceed $a$. Events for the different ages are disjoint. The transition in $T$ steps thus dominates a fixed positive multiple (depending on $N$) of the law obtained by drawing $a$ uniformly in that age range and independently drawing a fresh descriptor. Two initial laws can be coupled to agree with at least this probability in every $T$ steps while still different. Since $T=O_N(L)$, this proves the asserted exponential bound.

### 3. Entropy rate at high noise

Take $K=\lceil c L\ln L\rceil$, with $c$ large enough, depending on $N$, that the state at time $K$ is within $L^{-5}$ of stationarity uniformly in its starting state. Write $S$ for the descriptor and age at time $-2K$, and use the outputs at times $-2K+1$ through $-1$. Given $S$, these outputs and the current bit are jointly independent of the older outputs, including the output at $-2K$. Conditioning on $S$ can only decrease the conditional entropy of the current output, hence gives an upper bound on its deficit from the unconstrained output entropy. Put $c_k=E[Z_0Z_{-k}]$ and $I_k=I(X_0;X_{-k})$.

**BEC.** The loss is $t$ times $\ln2-H(X_0\mid Y_{-\infty}^{-1})$. In the enlarged conditioning just described, the mask is independent of everything else. With zero past revelations in the window, the deficit inside the factor $t$ is $D(d)+O(L^{-5}\ln L)$ by mixing from $S$. With exactly one revelation at lag $k\le K$, the conditional joint law of the revealed and current bits given $S$ is within $L^{-5}$ of the stationary pair. Its conditional entropy is $H(X_0\mid X_{-k})+O(L^{-5}\ln L)$ by the entropy continuity bound on binary pairs. With exactly one revelation at lag $k>K$, mix from the hidden state at that revelation for at least $K$ steps. This time the conditional deficit is $D(d)+O(L^{-5}\ln L)$, since the conditional current marginal is uniformly close to stationarity after averaging over the unknown state there. The event of two or more revelations costs at most $O(t(tK)^2)=o(t^{5/3})$ in the loss. Each one-revelation event has probability at most $t$, so
$$
C_0-R\le tD(d)+t^2\sum_{k=1}^K I_k+o(t^{5/3}).
$$
For the reverse bound, retain only the value of the nearest previous revelation when its lag is at most $K$, together with the independent mask. This gives $C_0-R\ge tD(d)+t^2\sum_{k=1}^K(1-t)^{k-1}I_k$. The factor $(1-t)^{k-1}$ can be replaced by 1 at a cost $O(t^3K^2)=o(t^{5/3})$ since $I_k\le\ln2$. For $1\le k<2L$, entropy continuity on binary pairs gives $I_k=D(g_L(k))+O_N(L^{-1}\ln L)$. For $2L\le k\le K$ use the $O_N(L^{-2})$ bound after (2). Thus $L^{-1}\sum_{k=1}^K I_k\to J_N$. With $D(d)=d^2/2+O(d^4)$, (1) proves the BEC limit.

**BSC.** Encode outputs by signs, so $E[Y_i\mid Z_i]=\sqrt t\,Z_i$. With the enlarged conditioning, let $P(y)$ denote the density of the output window relative to its uniform law, conditional on $S$, and let $G(y)$ denote the same density times the conditional prediction of $Z_0$. For a subset $A$ of the window, the Walsh coefficient of $G$ is $t^{|A|/2}E[Z_0\prod_{i\in A} Z_i\mid S]$. This follows by expanding the product of the conditional output densities $1+\sqrt t\,y_i Z_i$. For every possible $S$ and $y$, this product also gives $P(y)\ge (1-\sqrt t)^{2K}=1-o(1)$ since $K\sqrt t\to0$. Hence the mean square prediction under the true law is at most $(1+o(1))E_{\mathrm{Unif}}G^2$. In the latter quantity all degrees at least two cost
$$
\sum_{j\ge 2}\binom{2K}{j}t^j=O((Kt)^2)=o(L^{-2}).
$$
The constant coefficient is $d+O(L^{-5})$ by mixing. For degree one, when $k\le K$ the conditional pair moment differs from $c_k$ by at most $2L^{-5}$ by mixing before time $-k$. When $k>K$, mixing from the state at $-k$ to time 0 bounds the absolute conditional pair moment by $|d|+2L^{-5}$. Therefore uniformly in $S$,
$$
E_{\mathrm{Unif}}G^2=d^2+t\sum_{k=1}^K c_k^2+o(L^{-2}).
$$
The right side is $O_N(L^{-2})$ by (1), (2) and $K=O_N(L\ln L)$. If $v$ is the conditional prediction of $Z_0$, the output deficit is $E D(\sqrt t\,v)=t E v^2/2+O(t^2)$, uniformly for $|v|\le1$. This gives
$$
C_0-R\le td^2/2+(t^2/2)\sum_{k=1}^K c_k^2+o(t^{5/3}).
$$
For the reverse bound use $D(u)\ge u^2/2$ and project the conditional prediction of $Y_0$ onto the constants and the span of $Y_{-1}-E Y_{-1},\ldots,Y_{-K}-E Y_{-K}$. The covariance of these centered outputs is bounded above by $(1+Kt)$ times the identity, using independent channel noise and the trace bound $K$ for the input covariance. Their covariance vector with $Y_0$ has entries $t(c_k-d^2)$. The squared prediction norm is at least $td^2+t^2\sum_{k=1}^K(c_k-d^2)^2/(1+Kt)$, by projecting onto the linear combination with the covariance vector as coefficients. Replacing the squared terms by $c_k^2$ and the denominator by one costs $O(t^2 Kd^2+t^3K^2)=o(t^{5/3})$. Finally $L^{-1}\sum_{k=1}^K c_k^2/2\to J_N$ by (2), because the uniform $O_N(L^{-1})$ correlation error contributes $o(1)$ after normalization and $g_L(k)=0$ for $k\ge2L$. This proves the BSC limit.

### 4. How much memory buys a given improvement

Let $J=\int_0^1 F(u)\,du$. On $0\le x\le1$ we have $f_N(x)=1-x+x/(2N+1)$. On $1\le x\le2$ it is $(2-x)^2/(2N+1)$. For either channel,
$$
0\le J_N-J<\frac{1}{2N+1}.
\tag{3}
$$
For the BEC on $[0,1]$, the extra area is bounded by $(2N+1)^{-1}\int_0^1 x\operatorname{atanh}(1-2x/3)\,dx$, using the derivative of $D$ and $f_N(x)\le1-2x/3$. This integral is at most $(\ln 3)/4+1/8<1/2$, by $\operatorname{atanh}(1-2x/3)\le (\ln3-\ln x)/2$. On $[1,2]$ use $D(u)\le u\ln2\le u$, giving an additional bound $1/[3(2N+1)]$. For the BSC use the derivative bound $F'(u)\le1$ and $F(u)\le u$ on $[0,1]$, giving the same strict upper bound in (3).

For $\lambda=1$ and $N=32$ the bias term is $(39/65)^2/2=9/50$. The BEC has $J=\ln2-1/2<0.194$ and the BSC has $J=1/6$. With (3) the stated strict bounds follow, and $(N+1)L+12\le\lceil34s\rceil$ for $L=\lfloor s\rfloor$ and large $s$. For the comparison, the short-memory penalty constant is $\frac32(J_{\rm short}/2)^{2/3}$ by the December 13 result, where $J_{\rm short}=\int_0^1F(u)/u\,du$. For the BEC the first eight positive terms of $\sum_{j\ge1}[(2j)^2(2j-1)]^{-1}$ already exceed $0.278$, giving a constant above $0.400$. For the BSC $J_{\rm short}=1/4$, giving exactly $3/8$.

The unrestricted high-noise result gives loss constant $\min_{\lambda>0}[1/(8\lambda^2)+\lambda J]$. Its minimizer is $\lambda_*=(1/(4J))^{1/3}$. Using $\lambda=\lambda_*$ in Claim 1 and $A_N=1/2+O(1/N)$ gives an excess at most $O(1/N)$ by (3). For any fixed $b\ge6\lambda_*$, choose $N=\lfloor b/(2\lambda_*)\rfloor$ and $L=\lfloor\lambda_*s\rfloor$. The order bound is at most $\lceil bs\rceil$ for sufficiently small $t$ with $b$ fixed, and $N$ is proportional to $b$. This proves the stated limsup estimate. If $m(t)/s\to\infty$, for every fixed $b$ the order $m(t)$ is eventually at least $\lceil bs\rceil$. Apply the estimate before letting $b$ tend to infinity. No uniform-in-$N$ mixing constants are needed.

## Verification

The asymptotic claims use the proofs above. There is no paired Lean statement for this problem. I checked the setup against the catalog's no-feedback block capacity. A stationary legal input's rate is bounded above by that capacity by restricting its law to each finite block. The comparisons to the unrestricted and short-memory coefficients use the cited unrefereed attempts.

Run `python3 -B attempts/rll-constrained-noisy-capacity/code/critical_memory_checks.py` to check 1,050 blocks, 40 boundary cases, 240 pair moments, 32,260 renewal cases, and six rational constant comparisons. The catalog check, frozen-statement lock, and site build passed. The finite checks supplement the proof of the asymptotic limits.

## Dead ends

For a fixed interior erasure probability the single-site score of a Markov reference has an exact screening argument, but mixed log odds across different masks can have different signs. That calculation did not rule out higher-order exceptions. For the high-noise construction, fixed length blocks with one global random origin give the desired pair law after averaging over the origin. Revealing that origin to bound the entropy rate changes the leading pair term, and the descriptor chain retains a global residue class. The independent random length in each block removes that obstruction. The present estimates leave the optimal coefficient at a prescribed finite value of $m/s$ and exact capacity at interior parameters open.

## References

- I read all three prior attempts. [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) gives the unrestricted leading constant and a necessary memory scale. [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) treats fixed erasure and possible isolated exceptions. [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) gives the short-memory asymptotics and the pair converse used here.
- Y. Li and G. Han, *Asymptotics of Input-Constrained Erasure Channel Capacity*, IEEE Trans. Inf. Theory 64 (2018), 148–162. [Published record](https://hub.hku.hk/handle/10722/258610) and [author copy](https://hkumath.hku.hk/~ghan/Mutual_Information_Concavity_20.pdf), especially Corollary 2.5 and Theorem 4.2. Their series is valid for finite-order sources and their full first-order expansion is near zero erasure.
- H. D. Pfister, *The Capacity of Finite-State Channels in the High-Noise Regime*, [author preprint](https://arxiv.org/pdf/1001.1214), §4.2, analyzes first-order inputs for the high-noise constrained BSC. Its fixed-source expansion supplies neither a uniform remainder for growing memory nor an explicit source that recovers the unrestricted leading constant.
- A. Thangaraj, [*Dual Capacity Upper Bounds for Noisy Runlength Constrained Channels*](https://arxiv.org/pdf/1609.00189), Theorems 3 and 6, uses Markov test outputs for the BEC and BSC. B. Huleihel, O. Sabag, H. H. Permuter and V. Kostina, [*Capacity of Finite-State Channels With Delayed Feedback*](https://arxiv.org/pdf/2303.18008), studies delayed-feedback upper bounds. O. Sabag, H. H. Permuter and N. Kashyap, [*The Feedback Capacity of the Binary Erasure Channel With a No-Consecutive-Ones Input Constraint*](https://www.ee.bgu.ac.il/~haimp/IT_no_repeated_ones_erasure_channel.pdf), IEEE Trans. Inf. Theory 62 (2016), 8–22, explains the scope of the feedback formula and earlier first-order no-feedback bounds in its introduction and Section VI.

I searched for finite-order Markov optimality, growing Markov memory, high-noise constrained BSC capacity, and large-erasure no-feedback capacity. The sources above establish fixed-order expansions, achievable rates, or upper bounds. The advance over them and the prior attempts is an explicit input of order $O(t^{-1/3})$ that improves the sublinear-memory coefficient, with a tunable leading loss approaching the unrestricted coefficient on both channels.
