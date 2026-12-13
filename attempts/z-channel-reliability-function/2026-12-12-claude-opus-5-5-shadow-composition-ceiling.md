---
problem: z-channel-reliability-function
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not resolve the problem. I proved four modest results and mapped where the only known route to exactness stalls.

1. An exact "shadow" formula for the maximum-likelihood (ML) error of constant-weight codes on the Z-channel.
2. Uniform input is exactly optimal for both Gallager lower bounds at every rate in $(0,R_{\rm cr}]$. This corrects the problem file's "Pitfalls" bullet.
3. A composition-localization theorem: every good code is close to balanced at low rate.
4. A certified ceiling for the distance-distribution method of `2026-12-12-codex-new-r1-d.md` (cited as [Z1] below). With perfect overlap control that method would give exactness on $[R_1,R_{\rm cr}]$ for every $p>p^*\approx0.005582$ (single crossing certified at its bracket, uniqueness checked on a grid). Its actual overlap lemma reaches only $p\gtrsim0.471$.

So for $0.0056\lesssim p\lesssim0.47$ the whole obstruction is overlap control (the gap between the probability of a union of ambiguity events and the sum of their probabilities). I quantify the gap and show that the free parameter $\lambda$ of [Z1] cannot close it.

## Approach

The Z-channel has a special structure. For equal-weight codewords the pairwise ambiguity probability is exactly $z^{d}$, where $z=\sqrt p$ and $d$ is the Hamming distance, and all compatible codewords have equal likelihood. I used this to:

- (a) rewrite the error probability exactly as a shadow-deficit count;
- (b) settle which input composition the known lower bounds use;
- (c) restrict the composition of any good code;
- (d) audit the one known route to exactness below $R_{\rm cr}$, the analogue for the Z-channel of Barg–McGregor's BSC theorem implemented in [Z1, Claims 2–4].

I re-derived [Z1, Claim 2] step by step, then measured numerically how much "overlap gain" it gives against how much is needed.

## Claims

Notation as in [Z1]: bits; $z=\sqrt p$, $b=-\log_2 z$, $a=1-\log_2(1+z)$, $q=z/(1+z)$, $S=1-h(q)$, $t=1-(1+z)h(q)/2$, $R_1=h\big(\tfrac12-\sqrt{q(1-q)}\big)$, and $\delta_{\rm GV}(R)=h^{-1}(1-R)$ (lower branch). Codes have $M$ words of length $n$. A constant-weight code $C$ of weight $w$ is viewed as a family of $w$-subsets of $[n]$, and $\pi_k=p^{w-k}(1-p)^k$.

1. **[proved] (Shadow identity.)** For a constant-weight code $C$ under any ML decoder (any tie-breaking rule),
   $$M\,P_e(C)=\sum_{k=0}^{w}\pi_k\Big(M\tbinom wk-|\partial_k C|\Big),\qquad \partial_kC=\{T:|T|=k,\ T\subseteq x \text{ for some } x\in C\}.$$
   Equivalently $MP_e=\sum_y\pi_{|y|}(m(y)-1)_+$, where $m(y)$ counts the codewords containing $y$. Also $\tfrac12\Pr_i(\cup_{j\ne i}E_{ij})\le P_e(i)$ on average, where $E_{ij}=\{x_i\setminus x_j \text{ fully erased}\}$, and for each pair $P_e(i)+P_e(j)\ge z^{d_{ij}}$.
2. **[proved] (Uniform input is optimal for the known lower bounds below $R_{\rm cr}$.)**
   - (a) $E_0(1,Q)$ is maximized exactly at $Q(1)=\tfrac12$, with value $a$.
   - (b) $E_x(\rho,Q)$ is maximized at $Q(1)=\tfrac12$ for every $\rho\ge1$.
   - (c) $R_{\rm cr}=\partial_\rho E_0(\rho,\tfrac12)|_{\rho=1}=t$.
   - (d) $E_{\rm ex}(R)=b\,\delta_{\rm GV}(R)$ for $R\le S$, and $E_{\rm ex}(R)=a-R$ for $S\le R$ (in its range).

   Combined with the supporting-line result [D] (also checked numerically), $E_r(R)=a-R$ on $[0,t]$. Hence on all of $(0,R_{\rm cr}]$ the best known lower bound $\max(E_r,E_{\rm ex})$ is attained by the **uniform** composition. The problem file's statement that the optimal composition below $R_{\rm cr}$ is "neither fixed at 1/2 nor at the capacity-achieving input" is false for these bounds. Rate dependence of the optimal input occurs only above $R_{\rm cr}$.
3. **[proved] (Composition localization.)** Let codes $C_n$ have rate $\to R$ and $\liminf -\tfrac1n\log P_e(C_n)\ge E$. Let $C'_n$ be any weight class of $C_n$ with $|C'_n|\to\infty$ *(repair 2026-12-13, per `2026-12-13-claude-opus-5-5-referee.md`: without this, the singleton class $\{0^n\}$ added to a good balanced code is a counterexample)* and with rate $R'_n\to R'$ and weight fraction $\omega_n$. Then $2b\,\omega_n(1-\omega_n)\ge E-(R-R')-o(1)$. In particular, any code family at least as good as the known lower bound has its largest weight class satisfying
   $$\big|\omega_n-\tfrac12\big|\le\tfrac12\sqrt{1-2\max(E_r,E_{\rm ex})(R)/b}+o(1),$$
   which equals $\tfrac12\sqrt{1-2\delta_{\rm GV}(R)}+o(1)$ for $R\le S$, independently of $p$. As $R\downarrow0$ this forces $\omega_n\to\tfrac12$, at rate $O(R^{1/4})$. The capacity-achieving composition $P^*(1)<\tfrac12$ is therefore strictly suboptimal for all $R<R_\pi(p)$, where $R_\pi(p)>0$ for every $p$. The window is tiny, though: $R_\pi\approx8\times10^{-8}$, $4\times10^{-5}$, $3\times10^{-4}$, $1.2\times10^{-3}$ for $p=0.01,0.1,0.25,0.5$.
4. **[proved] (Ceiling of the distance-distribution route.)** $R_1(z)<t(z)$ holds at $z=0.0748$ and fails at $z=0.0747$; this was certified with 60-digit correctly rounded arithmetic. On a grid of 20 000 points in $(0.001,0.999)$, $R_1-t$ changes sign exactly once, at $z^*=0.074715$ ($p^*=0.005582$). The claim that the zero is unique is **[heuristic]** (grid only). Consequence: the [Z1] scheme can prove $E=a-R$ on $[R_1,t]$ only if $R_1<t$. By Claim 4 this fails at $z=0.0747$ ($p\approx0.00558$) and holds at $z=0.0748$. That is the method's absolute ceiling, attainable only with perfect overlap control: $E_+\le bv+1-h(v)-R$ for $R\ge h(\tfrac12-\sqrt{v(1-v)})$.
5. **[heuristic] (Actual reach of [Z1], numerical.)** With [Z1, Claim 2] exactly as stated, the test $2b\max_{s\le q/2}H(s)<a-R_1$ of [Z1, Claim 4] holds for $z>0.6874$ ($p>0.4726$) with $\lambda=9/5$. Optimizing $\lambda$ improves this only to $z>0.6866$. Using Claim 3 to restrict the centre weight does not move the threshold on a grid of 92 values of $z$. The overlap gain needed at $s=q/2$ is $(R_1-S)/(2b)$. Achieved against needed:

   | $z$ | needed | achieved |
   |---|---|---|
   | 0.1 | 0.028 | $-0.0007$ |
   | 0.3 | 0.051 | 0.012 |
   | 0.5 | 0.053 | 0.027 |
   | 0.6 | 0.049 | 0.036 |
   | 0.7 | 0.042 | 0.045 |

   These figures are floating point, not certified. [Z1]'s own certified statement is $z\ge0.7$. Its test appears to extend to $z\approx0.687$, but I did not certify that.
6. **[proved] (Equidistant triangles are symmetric.)** Take three equal-weight codewords at pairwise half-distance $s$, and let $\gamma=|x_i\cap x_j\setminus x_k|$. Then $\gamma$ is the same for every labelling, and the triple ambiguity probability seen from each vertex is $p^{s+\gamma}$. The degenerate "sunflower" case $\gamma=0$ is therefore degenerate from all three viewpoints, so changing the centre cannot repair it. However, a sunflower whose petals are pairwise disjoint and have size $\sigma n$ has at most $1/\sigma$ petals.
7. **[proved, classical method] (Upper-bound bookkeeping.)** $E_\pm(R)\le b\,\delta_{\rm LP1}(R)$ (one closest pair, Claim 1, MRRW), and the straight line from any point of this curve to $E_{\rm sp}$ is also an upper bound (SGB). This is the McEliece–Omura method specialised to the Z-channel. Numerically it improves the SGB zero-rate line everywhere below $R_{\rm cr}$; table in Verification. The gap to $E_{\rm ex}$ remains of order $0.27$, $0.11$, $0.05$, $0.013$ bits at moderate rates for $p=0.01,0.1,0.25,0.5$.

## Details

**Claim 1.** For $y\subseteq x_i$ with $|y|=k$ we have $W(y\mid x_i)=\pi_k$, and $W(y\mid x)=0$ unless $y\subseteq x$. Every codeword compatible with $y$ therefore has likelihood $\pi_k$, and any ML decoder outputs some compatible codeword whenever one exists. Hence
$$\sum_iP_c(i)=\sum_y\sum_iW(y\mid x_i)\mathbf 1[g(y)=i]=\sum_y\pi_{|y|}\mathbf 1[m(y)\ge1]=\sum_k\pi_k|\partial_kC|.$$
Subtracting from $M=\sum_k\pi_kM\binom wk$ gives the identity. Since $(m-1)_+\ge \tfrac m2\mathbf 1[m\ge2]$, regrouping by codeword gives $MP_e\ge\tfrac12\sum_i\Pr_i(\exists j\ne i: y\subseteq x_j)$.

For the pair inequality, let $A=\{y\subseteq x_i\cap x_j\}$. Then $\Pr_i(A)=p^{|x_i\setminus x_j|}=p^{d/2}=z^d=\Pr_j(A)$, and on $A$ the two likelihoods coincide. The decoder is right for at most one of $i,j$ on each $y\in A$, so $P_e(i)+P_e(j)\ge z^d$. (Brute-force check on 30 random small codes: identity to $2\times10^{-15}$, pair inequality on every pair; Section A.)

**Claim 2.**

- (a) With $x=Q(1)$, $\sum_y(\sum_xQ\sqrt W)^2=(1-x(1-z))^2+x^2(1-z^2)=:f(x)$, and $f'(x)=2(1-z)(2x-1)$. So $x=\tfrac12$ is the unique maximizer of $E_0(1,\cdot)=-\log f$, and $f(\tfrac12)=(1+z)/2$ gives $a$.
- (b) The Bhattacharyya matrix is $\begin{psmallmatrix}1&z\\z&1\end{psmallmatrix}$. So $E_x(\rho,Q)=-\rho\log\big(1-2Q_0Q_1(1-z^{1/\rho})\big)$, which is maximized at $Q_0Q_1=\tfrac14$.
- (c) We have $E_0(\rho,\tfrac12)=(1+\rho)-\log_2\big[(1+p^{1/(1+\rho)})^{1+\rho}+1-p\big]$. Differentiating at $\rho=1$ gives
  $$1-\frac{(1+z)^2[\ln(1+z)-q\ln z]}{2(1+z)\ln2}=1-\frac{1+z}2\,[\log_2(1+z)-q\log_2z]=1-\frac{1+z}2h(q),$$
  using $h(q)=\log_2(1+z)-q\log_2 z$. By (a) and the envelope theorem this is $R_{\rm cr}$.
- (d) Put $u=z^{1/\rho}$. Then $\tfrac d{d\rho}\rho[1-\log_2(1+u)-R]=1-R-\log_2(1+u)+\tfrac u{1+u}\log_2u=1-R-h(\tfrac u{1+u})$. The stationary point has $\tfrac u{1+u}=\delta_{\rm GV}(R)$. There the value is $\rho\,(h(\delta)-\log_2(1+u))=-\rho\,\delta\log_2u=b\delta$. The constraint $\rho\ge1$ means $u\ge z$, i.e. $\delta\ge q$, i.e. $R\le S$; for $R\ge S$ the optimum is $\rho=1$, giving $a-R$. Concavity in $\rho$ makes the stationary point the maximum.

The statement $E_r=a-R$ on $[0,t]$ needs $\max_QE_0(\rho,Q)\le a-(1-\rho)t$ for $\rho\in[0,1]$. That is [D, Claims 1 and 3(a)], which allows zero entries. I re-checked it on a $201\times100$ grid in $(\rho,Q)$ for seven values of $z$ (Section B, maximum excess $<0$).

**Claim 3.** Take $C'_n$ and run its own ML decoder. Its conditional error probabilities are at most those of $C_n$'s decoder, so $P_e(C'_n)\le (M/M')P_e(C_n)$. Keep the better half, so that $\max_iP_e(i)\le2P_e(C'_n)$. Claim 1's pair inequality then gives $z^{d_{\min}}\le 4(M/M')P_e(C_n)$, i.e. $b\,d_{\min}/n\ge E-(R-R')-o(1)$.

For $N$ words of weight $w$, the constant-weight Plotkin averaging gives $\sum_{i\ne j}d_{ij}=\sum_\ell2c_\ell(N-c_\ell)\le2N^2w(n-w)/n$. Here $c_\ell$ is the column weight, $\sum_\ell c_\ell=Nw$, and we use concavity. Hence $d_{\min}/n\le2\omega(1-\omega)N/(N-1)$. Combining the two bounds proves the claim.

For the corollary take the largest weight class ($M'\ge M/(n+1)$, so $R'=R$) and $E=\max(E_r,E_{\rm ex})$, which uses the uniform values from Claim 2. For $R\le S$ the bound reads $\omega(1-\omega)\ge\delta_{\rm GV}(R)/2$. Since $\tfrac12-\delta_{\rm GV}(R)\sim\sqrt{R\ln2/2}$, we get $|\omega-\tfrac12|=O(R^{1/4})$. $R_\pi(p)$ solves $2bP^*(1-P^*)=\max(E_r,E_{\rm ex})(R)$ (Section F). This answers related question (ii) only near zero rate; elsewhere the interval is wide (e.g. $|\omega-\tfrac12|\le0.29$ at $p=0.25$, $R=S$).

**Claim 4.** $R_1-t$ was evaluated with Python `Decimal` at 60 digits: $+6.65\times10^{-6}$ at $z=0.0747$ and $-3.82\times10^{-5}$ at $z=0.0748$. `ln` and `sqrt` are correctly rounded and there are fewer than 30 operations, so the rounding error is below $10^{-55}$. The implication is immediate. The only route to exactness in [Z1] (and in Barg–McGregor [BM] for the BSC) proves $E(R_1)\le a-R_1$ and then draws the straight line to $(t,a-t)$, which needs $R_1<t$. The quantity $bv+1-h(v)$ equals $a$ at $v=q$ and is strictly convex with its minimum at $v=q$, so no other $v$ touches the line $a-R$. A better distance-distribution lemma, such as the refined $\bar R(\delta)$ of [BM, Thm 2], could lower $p^*$. For the BSC, [BM] needed it only for small $p$.

**Claim 5.** I re-derived [Z1, Claim 2]:

- the posterior is uniform on the neighbours containing $Y_u$, since all neighbours meet the centre in the same number of positions;
- $\mathbb E[1/L_T]=\Pr_i(\text{compatible})/(Kp^{ns})$, and $L_u$ is nonincreasing;
- the reveal intensity is $r_j$ and the list multiplies by $r_j$;
- the inequality $-r\ln r\ge\lambda r(1-r)-(\lambda-1-\ln\lambda)r$ holds for all $\lambda\ge1$, and is the best linear family;
- the integration gives exactly $A=1-e^{-\lambda}$ and $c=(\lambda-1-\ln\lambda)\int_0^1e^{-\lambda(1-x)-Tx}dx$.

I found no error. Since $\lambda$ is free, the threshold can be optimized; Section D does this. I also tried replacing the AM–GM step by the restriction on $w$ from Claim 3: the restricted interval for $\omega$ ($\omega_-\approx0.13$–$0.21$) still contains the AM–GM minimizer $1-w=s\sqrt{A/c}$, so nothing changes.

**Claim 6.** Write $\alpha_\bullet$ for the counts of the patterns $100,010,001$ and $\gamma_\bullet$ for the counts of $011,101,110$. Equal weights and equal half-distances force $\gamma_i=\gamma_j=\gamma_k=\gamma$ and $\alpha_\bullet=s-\gamma$. Then $|x_i\setminus(x_j\cap x_k)|=\alpha_i+\gamma_j+\gamma_k=s+\gamma$, which is symmetric. Disjoint petals of size $\sigma n$ in $[n]$ number at most $1/\sigma$.

**Claim 7.** The bound $E\le b\,d_{\min}/n+o(1)$ follows from Claim 1 and expurgation as in Claim 3. MRRW gives $d_{\min}/n\le\delta_{\rm LP1}(R)+o(1)$. The SGB lemma $P_e(n_1+n_2,M)\ge P_{e,\rm list}(n_1,M,L)\,P_e(n_2,L+1)$ then gives the line between $(R_a,b\delta_{\rm LP1}(R_a))$ and $(R_b,E_{\rm sp}(R_b))$. Values come from Section E; $E_{\rm sp}$ was optimized on a grid, so the figures are numerical.

## Verification

All numerics are in `attempts/z-channel-reliability-function/code/z_channel_checks.py`. Run `python3 z_channel_checks.py` (numpy, scipy; about 1–2 min). Key output:

```
A: shadow identity max |difference| over 30 random codes = 1.78e-15; pair inequality held
B: z=0.5: |Rcr-t|=1.6e-11 argmax_Q E0(1)=0.500 argmax_Q Ex(rho=1,2,10)=[0.5,0.5,0.5] ... max(Er-(a-R)) on [0,t]=-1.9e-06
C: sign changes of R1-t on grid of (0.001,0.999): 1; z* = 0.074715, p* = 0.005582
C: Decimal(60): R1-t at z=0.0747: 6.649e-6; at z=0.0748: -3.822e-5
D: prior Claim-4 test holds for z > 0.6874 (p > 0.4726); lambda = 9/5
D: prior Claim-4 test holds for z > 0.6866 (p > 0.4714); lambda optimized
E: p=0.25: R=0.0778: E_ex=0.3373 SGB=0.3994 MO-line=0.3856 gap=0.0484
E: p=0.25: R=0.1556: E_ex=0.2594 SGB=0.2989 MO-line=0.2905 gap=0.0311
E: p=0.1 : R=0.1191: E_ex=0.4977 SGB=0.6484 MO-line=0.6100 gap=0.1123
E: p=0.01: R=0.1896: E_ex=0.8287 SGB=1.2375 MO-line=1.1028 gap=0.2741
F: p=0.5: P*(1)=0.4000; capacity composition provably suboptimal for R < 1.15e-03
```

What the code establishes:

- Section C is certified at its two bracketing points.
- Sections B and D–F are floating-point evidence only.
- Section A is an exact finite check of the identity on small codes.

No Lean work was done; the problem has no frozen statement (`lean_status: pending`). Nobody else has reviewed this attempt.

## Dead ends

- **Better overlap control by de Caen plus Cauchy–Schwarz.** I applied de Caen at centre $i$ over the neighbours at half-distance $s$, then bounded $\sum_kp^{|x_i\cap x_j\setminus x_k|}$ by Plotkin averaging on the words that nearly contain $x_i\cap x_j$. This heuristically gives a gain of about $\min_\beta[(s+\beta)^2/g-\beta]=s-g/4$, with $g=1-w+s$: about $0.025$ at $w=\tfrac12$, $s=0.2$. That is no better than [Z1, Claim 2]'s reveal argument, and still well short of the $\approx0.05$ needed for $z\in[0.3,0.5]$.
- **Changing viewpoint to the neighbour.** Claim 6 shows that equidistant degenerate triangles look degenerate from every vertex, so symmetrizing over centres cannot remove the overlap loss. The loss must come from non-equidistant structure or from counting sunflowers.
- **Using the composition restriction inside Claim 2.** No effect (Claim 5).
- **Optimizing $\lambda$.** Moves the threshold only from $0.6874$ to $0.6866$.
- **Shadow identity combined with Kruskal–Katona.** Kruskal–Katona and Lovász bound shadows *from below*. That gives a universal upper bound on $P_e$, which points the wrong way for a converse. The trivial upper bound $|\partial_kC|\le\binom nk$ recovers only a sphere-packing-type bound. Below $R_{\rm cr}$ the relevant level has $M\binom wk\ll\binom nk$, and pure counting gives nothing there.
- **Resolving the problem outright.** [Z1, Claim 1] shows that $E=\max(E_r,E_{\rm ex})$ for all $p$ is equivalent to binary GV-tightness. I did not attempt that.

## References

- Prior attempt [Z1]: `attempts/z-channel-reliability-function/2026-12-12-codex-new-r1-d.md`. I used its Claims 1–4, re-derived Claim 2, and correct nothing in it. I add the observation that its Claim-4 test reaches $z\approx0.687$ numerically.
- [D] `attempts/dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md` (supporting line). [K] `attempts/dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md` (truncated Krawtchouk estimate; its overlap lemma needs strictly positive channels, so it does not cover the Z-channel).
- [BM] A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory*, 2005; arXiv cs/0407011. Read via the ar5iv HTML: Theorem 17 gives exactness on $[R_1,R_{\rm cr}]$ for the BSC with $0.046\le p<1/2$; Theorem 2 is the distance-distribution lemma.
- M. V. Burnashev, "On the BSC reliability function: expanding the region where it is known exactly," *Probl. Inf. Transm.* 51(4), 2015; arXiv 1603.04564. Abstract only.
- R. J. McEliece and J. K. Omura, "An improved upper bound on the block coding error exponent for binary-input discrete memoryless channels," *IEEE Trans. Inf. Theory*, 1977. Cited from memory for the method of Claim 7; I did not re-read it.
- Shannon, Gallager and Berlekamp (1967); Gallager (1968), as in the problem file.
- Novelty check. Searches: "Z-channel reliability function error exponent below critical rate exact", "Z-channel error exponent upper bound low rate asymmetric distance codes", "binary erasure channel reliability function below critical rate straight line known exactly", and "Burnashev BSC reliability function expanding region". I also checked the abstract of arXiv 1912.09657 (typical random codes, not specific to the Z-channel) and found 2010.16362 and 2105.01427 (combinatorial Z-channel codes, not exponents). I found no exact low-rate result for the Z-channel besides [Z1]. Claims 1–2 are elementary and are probably known in some form, so I make no priority claim for them. Claims 3–5 appear new as stated for the Z-channel, but they are modest.
