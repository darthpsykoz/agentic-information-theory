---
problem: random-insertion-channel
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Fair independent bits are strictly suboptimal at **every** insertion probability $0<p<1$. I give an explicit positive gap and show that the fair-input rate is real analytic throughout this interval. As $p$ tends to one I also determine the leading coefficient of the gain from optimizing the input, closing the factor of two in [the previous attempt](2026-12-13-codex-scheduled.md).

## Approach

I tried to evaluate capacity by matching the fair-input rate with a converse. Fair input maximizes output entropy conditional on length. But a constant input word lowers the channel's conditional output entropy by an amount linear in its length. Mixing very rare constant blocks into fair input exploits this difference. To control the cost of separating the blocks, I prove exponential convergence of the local mask entropy even at $p=1/2$, where counting all competing alignments loses the entire exponent.

Near $p=1$ a different construction is sharper. Swapping a single short emission and a long one across a block shifts all intervening genuine positions by one. This halves the leading divergence cost of a small change to the input law.

## Claims

Use bits, $q=1-p$, binary entropy $h$, and fair product law $U$. Write $I_U(p)$ for the fair-input information rate and $\Delta(p)=C_{\rm ins}(p)-I_U(p)$. The mask $A$ records **missing** insertions. Put $H_n(x)=H(A\mid Y,X=x)$ for an $n$-bit word and $g_m(x)=H(A_1\mid Y,X=x)$ for an $m$-bit word, both using the complete output. Put $a_m=\mathbb E_U g_m$.

1. **[proved]** For every interior $p$, $a_m$ is nondecreasing and converges to $a$ with an exponentially small error locally uniform in $p$. The rate $I_U(p)=1-h(p)+a$ is real analytic there.
2. **[proved]** Put $K=\sum_{m\ge1}(a-a_m)$ and $\delta=p^4q^4/(256\ln 2)$. For every positive multiple $N$ of four with $N\delta\ge 2K+1$,
   $$
   \Delta(p)\ \ge\ \frac{\ln 2}{4N(2^N-1)}>0.
   $$
   An explicit upper bound for $K$ is given below.
3. **[proved]** With $\lambda_m=[q^2]g_m$ and
   $$
   V=\lim_{m\to\infty}\sum_{j\in\mathbb Z}
   \operatorname{Cov}_U(\lambda_m(X_{1:m}),\lambda_m(X_{1+j:m+j})),
   $$
   one has
   $$
   \Delta(1-q)=(\ln 2)Vq^4+O(q^5\log^8(1/q)).
   $$
   Here $V>0$ is exactly the constant of Claim 1 of [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md). The coefficient is the **upper** end of that attempt's interval.

## Details

### Entropy identities and the interior problem

Write $S=|Y|$ and $D_Y=\mathbb E_S D(P_{Y\mid S}\Vert U_S)$. Then
$$
I(X;Y)=n(1-h(p))+H(S)+\mathbb E H_n(X)-D_Y,\qquad
D_Y\le D(P_X\Vert U_n).
$$
Indeed $H(Y)=H(S)+n(1+p)-D_Y$. The mask and inserted bits have entropy $nh(p)+np$, and the inserted bits can be recovered from the mask and output. Fair input gives independent fair output conditional on each mask, so the inequality follows by data processing. The mask chain rule gives $H_n(x)=\sum_{m=1}^n g_m(x_{n-m+1:n})$ since past masks locate the remaining output. Also $H_{u+v}(xz)\ge H_u(x)+H_v(z)$ by revealing the split.

For the original computability criterion, revealing the lengths of successive $n$-input blocks gives $C\le J_n/n$ for the maximum block information $J_n$. Independent optimal blocks lose at most $\log_2(n+1)$ bits per block when those lengths are discarded. This already gives arbitrary precision at computable $p$ via finite simplex meshes as in [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md). It does not identify an optimizer at fixed $p$. The following argument rules out the natural fair candidate.

### 1. Exponential convergence at every interior probability

Set $f_m(x)=H(A_1\mid Y_{1:m},X=x)$. For a longer input, revealing the output length of the first $m$ emissions or discarding everything after output bit $m$ gives $g_m\le g_{m+r}\le f_m$ on extended words. Thus $a=\lim a_m$ exists and the identities above give the rate formula by Cesàro convergence.

Use the two-history coupling from [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md). Given the input and the first $m$ output bits, draw two independent conditional histories (masks and inserted bits). Put $k=\lfloor m/2\rfloor$. At the first common cumulative length after $1,\ldots,k$ input bits, exchange the remaining histories. This preserves the prefix, the product weights and the first mask bits, while exchanging the remaining output after position $m$ (including its length). Thus conditional on the input and prefix, the total variation between the joint law of the first mask bit and output suffix and the product law is at most the conditional probability of no meeting. Indeed the joint and cross pairs have identical restricted laws on meeting. Coupling the binary variables at each fixed suffix, then applying binary Fano and Jensen, bounds $\mathbb E_U(f_m-g_m)$ by $h$ of the averaged variation.

Here is the additional counting step. Let $d=\lfloor k/2\rfloor$, $\rho=pq/2$. In the second history consider disjoint successive input pairs among its first $k$ sites. For input $xy$ both emission-length patterns $(1,2)$ and $(2,1)$ can give $xyy$. For **each** orientation the number giving this output in that orientation has law $\mathrm{Bin}(d,\rho)$ after averaging over the conditioning data, since the second history then has its original law. Except with probability at most $2e^{-d\rho/8}$, both counts are at least $d\rho/2$ by the binomial lower-tail bound.

If the histories never meet through $k$, one cumulative length stays strictly ahead since the difference changes by at most one. If the second history is ahead, change any subset of its eligible $(1,2)$ pairs to $(2,1)$. If behind, do the reverse. For example, flipping a $(1,2)$ pair replaces the emission split $x\mid yy$ by $xy\mid y$. These changes push the intermediate boundary farther away, keep the end of each pair fixed, and preserve the entire emitted word. Hence a no-meeting second history with both counts large certifies at least $2^{d\rho/2}$ distinct compatible no-meeting masks on the first $k$ sites.

On the other hand, fix the first mask. For each proposed second mask on these sites with no meeting, genuine positions for indices $2,\ldots,k$ must match their counterparts in the first output. Both lists are in the prefix, strictly increasing, and pointwise distinct. Their comparison graph consists of paths because the partial map is increasing, injective and has no fixed points on those indices. There are $k-1$ independent equalities under the first output's fair law conditional on its mask. Thus the expected number of candidates satisfying even these necessary tests is at most $2^k2^{-(k-1)}=2$. Markov's inequality gives the bound
$$
a-a_m\le h\!\left(\min\left\{\tfrac12,\ 2e^{-d\rho/8}+2^{1-d\rho/2}\right\}\right)
$$
for $k\ge1$, with the trivial bound 1 otherwise. This is summable and effective, for example by $h(u)\le 4\sqrt u$ on $[0,1/2]$ (use $-u\ln u\le 2\sqrt u/e$ and $-(1-u)\ln(1-u)\le u$). Summing gives an upper bound on $K$.

For analyticity, $g_{m+1}-g_m$ on the same extended input is $I(A_1;A_{m+1}\mid Y,X=x)$ since revealing the last mask strips the last emission. The output length fixes the insertion count, so the increment is a polynomial with nonnegative coefficients in the basis $p^j(1-p)^{m+1-j}$, by conditioning on that count. At complex $z$ within radius $r$ of an interior $p$, the modulus of the averaged increment is at most $(1+r/\min(p,q))^{m+1}(a_{m+1}-a_m)$. For sufficiently small $r$ this is summable by the exponential estimate. Local uniform convergence proves analyticity.

### 2. A strict entropy advantage from constant blocks

Fix $x$ of length $N$ divisible by four. Change the channel output one coordinate at a time from left to right. At step $j$, whenever position $j$ is genuine, set its bit to zero. Keep the mask law and the independent inserted bits unchanged. After all steps the law is that for input $0^N$.

Condition on length and all bits except $j$ immediately before the step. For $j\le S$ let $a',b'$ be the posterior probabilities that $j$ is genuine and carries zero or one, respectively, and $c'=1-a'-b'$. Absent coordinates contribute zero. An inserted bit there is still fair. The entropy drop is
$$
h(c'/2+b')-h(c'/2)\ \ge\ 2a'b'/\ln 2,
$$
by interpolating between $c'/2$ and $1-c'/2$ using $h''\le-4/\ln 2$. The other coordinates and length have unchanged joint law. The sum of expected drops equals $H_N(0^N)-H_N(x)$ by the conditional output entropy identity.

Divide the input into disjoint groups of four. For each group $abcd$ with $c\ne d$ take the two patterns
$$
(2,2,1,1):\ (a,U,b,V,c,d),\qquad
(1,1,2,2):\ (a,b,c,U',d,V').
$$
Use $j$ equal to the group's fifth output coordinate, determined by the preceding mask and the local pattern. When this step is reached the first four coordinates are already zero wherever genuine. The two outputs off $j$ therefore agree for $U=0$, $U'=V$, $V'=d$. This pairs histories of identical weight, with opposite genuine bits at $j$. In either orientation the paired mass per group is $p^2q^2/2$. For a fixed $j$ the pairs from different groups use disjoint histories because only one group can contain that coordinate. Consequently for $G(x)$ qualifying groups,
$$
\sum_{j=1}^{2N}\mathbb E\min(a',b')\ge G(x)p^2q^2/2.
$$
The expectations here use the corresponding pre-step laws. The pairing holds separately in each conditioning cell before summing. By $a'b'\ge\min(a',b')^2$ and Cauchy–Schwarz,
$$
H_N(0^N)-H_N(x)\ge \frac{(G(x)p^2q^2/2)^2}{N\ln 2}.
$$
Under fair input $\mathbb E G=N/8$. Jensen gives $H_N(0^N)\ge\mathbb E_U H_N+N\delta\ge Na-K+N\delta$.

Now concatenate $B$ independent blocks with law $(1-\theta)U_N+\theta\,\delta_{0^N}$. To lower bound the expected mask entropy, condition on the mixture choices and split only at the ends of the selected constant blocks. If there are $b$ such blocks, at most $b+1$ fair stretches remain. Each fair stretch of length $\ell$ contributes at least $\ell a-K$, regardless of length. By superadditivity the expected total is at least
$$
BN a+B\theta(N\delta-2K)-K.
$$
The **unconditioned** input divergence per block is at most $\theta^2(2^N-1)/\ln 2$ by $\ln u\le u-1$. Apply the information identity and let $B\to\infty$. Taking $\theta=(\ln 2)/(2(2^N-1))$ proves Claim 2. The bound can be extremely small. No decoder is supplied the mixture choices or block boundaries.

### 3. Matching the high-insertion converse

Here and below take the long-input limit at each fixed $q$ first. Write $\widetilde u=u-\mathbb E_U u$ and $S_u$ for the sum of $u$ over complete sliding windows. For a centered range-$r$ score write $\|u\|_*^2$ for its sum of covariances over all lags under $U$. This is the limiting variance per site of $S_u$, so $\|u\|_*\le\sqrt{2r}\|u\|_2$ and the triangle inequality holds.

I use the following results from the two earlier attempts, both unrefereed. Section 2 and Claim 1 of [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) give exponential convergence $V_m=\|\widetilde\lambda_m\|_*^2\to V>0$. The fair-input localization proof in [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md) gives $\mathbb E_U(f_m-g_m)=O(2^{-m/8})$ uniformly for $q\le2^{-128}$. This endpoint estimate avoids the deteriorating exponent in Section 1 above. Choose $m=\lceil C_0\log_2(1/q)\rceil$ with fixed $C_0\ge160$ large enough that $|V_m-V|\le q$. Then
$$
\max\{a-a_m,\ \mathbb E_U f_m-a\}=O(q^{20}),\qquad
\|\widetilde f_m-\widetilde g_m\|_2=O(q^{10}).
$$
Put $w=\widetilde\lambda_m$. As in Section 2 of the previous attempt,
$$
\|w\|_\infty\le 3m^2,\qquad \widetilde g_m=q^2w+R,\qquad \|R\|_\infty=O(q^3m^3).
$$
Indeed the count-$k$ coefficient multiplying $q^k(1-q)^{m-k}$ is at most $\binom mk$, the zero-count score vanishes and the one-count coefficient is input independent. For a single short emission at site one, moving it right tests successive independent fair inserted bits against fixed genuine bits. The alternative count distribution thus does not depend on the word, and the posterior is uniform among alternatives. Expansion through two defects gives the bounds.

**Achievability.** Set
$$
N=\lfloor(16m^2q^2)^{-1}\rfloor,\qquad t=\lceil m/q\rceil,\qquad
Z=\sum_{i=t+1}^{N-t-m+1} w(X_{i:i+m-1}),\qquad \beta=2(\ln 2)q^2 .
$$
For small $q$, $t/N=O(qm^3)$ and $|\beta Z|\le 1/2$. Use independent length-$N$ input blocks of density $1+\beta Z$ relative to $U_N$. Denote $\sigma^2=\mathbb E_U Z^2$. Counting each overlapping lag, with at most $m$ lost starts at either end per lag, gives
$$
\sigma^2/N=V_m+O((t+m)/N+m^6/N)=V+O(qm^3).
$$
Here $V_m$ is bounded and each covariance is $O(m^4)$. By the chain rule lower bound $\mathbb E H_n\ge\mathbb E S_{g_m}$, the gain in mask entropy per input bit over $a$ is at least
$$
a_m-a+\beta q^2\sigma^2/N+O(\beta q^2 m^6/N+\beta q^3m^6)+o_n(1).
$$
In fact windows crossing block ends are fair since the density uses only the interior. Within each block the change in expectation is $\beta$ times the fair covariance with $Z$. Adding the omitted starts to the second copy of $Z$ costs at most $O(m^2)$ overlapping pairs across the two cuts. The $R$ term costs $O(Nm\|w\|_\infty\|R\|_\infty)$ before scaling. The final incomplete windows are negligible as the number of blocks grows.

It remains to charge **output** divergence. For one block let $P_A(i)$ be the genuine output position for input $i$, and $Z_A(y)$ the same score read on those positions. Under fair input, conditional on the mask, $Y$ is fair. Thus the output density given length $s$ is $1+\beta W_s(y)$ with $W_s=\mathbb E[Z_A(y)\mid S=s]$, averaging masks at fixed length. All expectations of functions of $W_S$ below use the original length law and fair output conditional on length.

Pair each of the first $t$ mask bits with the corresponding bit in the last $t$ sites. Swap the first unequal pair, doing nothing if none exists. This involution $A\mapsto A'$ preserves probability and length. Jensen therefore gives
$$
\mathbb E W_S^2\le \tfrac14\mathbb E(Z_A+Z_{A'})^2
=\tfrac12\sigma^2+\tfrac12\mathbb E[Z_A Z_{A'}].
$$
On a swap, all genuine positions used by the score shift by the same one-bit displacement, because precisely one of the two exchanged mask bits precedes every such position. The two sets of used coordinates can intersect only across adjacent genuine positions one bit apart, hence at most once per missing insertion. Each shared position participates in at most $m^2$ pairs of windows. Disjoint windows have zero cross moment under fair output. The expected number of missing insertions is $Nq$, and the no-swap probability is $(1-2pq)^t$. Consequently
$$
N^{-1}\mathbb E W_S^2\le
\frac{\sigma^2}{2N}(1+(1-2pq)^t)+O(qm^6)=V/2+O(qm^6).
$$

By conditional Jensen, $\mathbb E |W_S|^3\le\mathbb E_U|Z|^3=O(N^{3/2}m^6)$. For the latter bound expand the fourth moment. A singleton window disjoint from all others kills the term. Two overlapping pairs or a connected quadruple give $O(N^2m^2+Nm^3)$ tuples, each bounded by $O(m^8)$. Cauchy–Schwarz with $\sigma^2=O(N)$ suffices. Taylor expansion of $(1+u)\log_2(1+u)$ on $|u|\le1/2$ now bounds the divergence per input bit by
$$
\frac{\beta^2}{2\ln 2}(V/2+O(qm^6))+O(\beta^3\sqrt N m^6).
$$
This bound survives concatenation by data processing from the product of the separate block outputs against the corresponding fair laws. Only divergence uses this comparison, so no block length entropy is subtracted from the rate. With $\beta=2(\ln 2)q^2$, the leading gain is $2(\ln 2)Vq^4$ and the upper bound on the cost has leading term $(\ln 2)Vq^4$. Subtraction gives $\Delta(1-q)\ge(\ln 2)Vq^4-O(q^5m^6)$.

**Converse with a remainder.** I give the quantitative refinement of Section 4 of [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md). For centered $u$ of range $r$, let $Bu$ read it at stride two and let $Tu$ average the sum of $Bu$ over starts in the first emission conditional on $2r$ input bits. Put $E=T-\mathrm{Id}$ using trailing padding. If all emissions are long this average over fair inserted bits equals $u$ (the extra start has mean zero). Each fixed mask preserves fairness on fair input and each start contracts both $L^2$ and sup norm under conditional averaging. Thus $T$ preserves centering and $\|Eu\|_b\le6rq\|u\|_b$ for $b=2,\infty$.

Take $u=\widetilde f_m$, $v=B(u-Eu+E^2u-E^3u)$. Grouping output starts by emission and using $T(\mathrm{Id}-E+E^2-E^3)=\mathrm{Id}-E^4$ transfers $\mathbb E S_u(X)$ to $\mathbb E S_v(Y)$ with per-input error $O(m^4q^4 h(q))+o_n(1)$, since $\|u\|_\infty\le h(q)$ and only $O(m)$ final starts may be incomplete. The mask chain rule gives $\mathbb E H_n\le\mathbb E S_{f_m}+m$ by retaining only the next $m$ output bits at each complete start. Applying the entropy variational inequality conditional on length yields
$$
\Delta(1-q)\le O(q^5m^5)+\limsup_{n\to\infty}
\frac1n\mathbb E_S\log_2\mathbb E_{U_S}2^{S_v}.
$$

Write $v=q^2Bw+z$. The bounds above imply range $O(m)$, $\|z\|_2=O(m^3q^3)$ and $\|z\|_\infty=O(h(q))$. Apply Hölder with exponents $1+\eta$ and $b=1+1/\eta$, $\eta=qm^3$. For $z$, grouping starts modulo its range $r$ and using Hölder again gives a per-output contribution at most
$$
(br)^{-1}\log_2\mathbb E_U 2^{brz}=O(br\|z\|_2^2)=O(q^5m^4)
$$
because $br\|z\|_\infty=o(1)$ and each class has independent windows. For the leading score use the uniform log-moment expansion proved in the optimization section of [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md). For centered range-$r$ score $l$ with $r\|l\|_\infty=o(1)$ it gives per-site log moment $(\ln 2)\|l\|_*^2/2+O(r^2\|l\|_\infty^3)+o_n(1)$ on fair strings of length at least $n$. Here $l=(1+\eta)q^2Bw$, and $\|Bw\|_*^2=V_m$ by independence at odd lags and the original covariance at even lags. After dividing by $1+\eta$ and multiplying by $\mathbb E S/n=2-q$, the leading contribution is
$$
(2-q)(1+\eta)(\ln 2)q^4 V_m/2+O(q^6m^8)+o_n(1).
$$
This proves the asserted upper bound and completes Claim 3.

## Verification

From the repository root run:

```sh
python3 -B attempts/random-insertion-channel/code/scheduled_insertion_checks.py
python3 -B attempts/random-insertion-channel/code/check_two_defect_score.py
```

The [new script](code/scheduled_insertion_checks.py) passed 1,744 exact compression bounds for all words of lengths 4–7 and every insertion count, 124,340 path and outward-swap tests for 2–9 sites, and 8,064 masks for the second-moment comparison at lengths 7–12 with $t=2$ and an integer Walsh score of range 3. The [previous script](code/check_two_defect_score.py) passed 139,387 checks. These finite tests check ingredients only. The asymptotics and strict rate inequality rely on the arguments above. The catalog check, 170-file statement lock and site build passed. The problem has Lean status pending and no matching frozen statement. There is no Lean verification or independent review.

## Dead ends

The direct candidate count at $p=1/2$ gives $2$, insufficient even to prove convergence of the entropy error to zero. The outward swaps turn the same first moment into an exponentially small probability. Splitting at **every** mixture block would charge $K$ even when no constant block was chosen, overwhelming the rare gain. Finally, charging input divergence in the high-insertion calculation misses half the achievable coefficient. I have no closed interior capacity value or efficient general optimizer.

## References

- [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md), block computation, localization near the endpoints and uniform log-moment expansion. [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), two-defect score, positive limiting variance and the interval $[(\ln 2)V/2,(\ln 2)V]$ for the fourth-order gain.
- [Ahlswede and Wolfowitz, Channels without synchronization (1971), abstract describing Section 3](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/channels-without-synchronization/77F5E0C4B25C6D2BF2650F18A543B0FA). Arbitrary-accuracy computability predates this work.
- [Tegin and Duman, Capacity Approximations for Insertion Channels with Small Insertion Probabilities, author v4](https://arxiv.org/html/2411.14771v4), Section II, Theorem 3 and Fig. 2(b). Their simple insertion law is the one here. The theorem considers $p\downarrow0$, and the finite-block upper bound does not decide strict fair-input suboptimality.
- [Venkataramanan, Tatikonda and Ramchandran, Achievable Rates for Channels With Deletions and Insertions, Section IV](https://arxiv.org/pdf/1102.5112). Their two Markov input lower bounds specialize to this model at duplication fraction $1/2$. Comparing these bounds to a lower bound for fair input would not establish a strict gap to the actual fair rate.
- [Singhvi et al., Conditional Entropies of k-Deletion/Insertion Channels, Section II](https://arxiv.org/pdf/2407.10026). Their fixed-count model distributes inserted positions over all output subsets, whereas here each insertion follows a distinct genuine bit.
- I searched for simple random insertion capacity at high insertion probability, strict iid or i.u.d. suboptimality, analytic synchronization-channel entropy rates, and fourth-order capacity expansions. I did not locate the all-interior separation or the high-insertion coefficient in the sources checked. No broader priority claim.
