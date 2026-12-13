---
problem: interactive-coding-capacity-bec
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain a strict converse below one-way capacity for every interior erasure probability in the fixed-order model. I also give a binary simulation and prove existence of the limiting high-erasure capacity ratio. The exact capacity, the value of that limit and the sharp small-noise overhead remain open here.

## Approach

Fix the erasures and coins. Count runs of like speakers among surviving bits. In binary pointer jumping, learning a later bit before an earlier opposite-party choice is settled leaks information about the unused subtree. I charge all such inversions simultaneously and average over what counts as settled.

## Claims

Write $e=\varepsilon$, $q=1-e$, $C=C_{\rm int}$, $c=\pi^2/(12\ln 2)-1>0$ and $\beta=c/(2+c)$.

1. **[proved]** $C(e)\le q(1-\beta e/(1+e))$. Thus equality fails throughout $(0,1)$ and $\liminf_{e\downarrow0}(1-C(e))/e\ge 1+\beta$.
2. **[proved]** $C(e)\ge q/[2(1+e)]$ with private coins and a predetermined schedule.
3. **[proved]** $\displaystyle\lim_{e\uparrow1}C(e)/q=\sup_{0<a<1}C(a)/(-\ln a)\in[1/4,1-\beta/2]$.

## Details

**1. A cost for out-of-order information.** Use a full binary tree of depth $T$ with independent fair labels at internal nodes, owned by Alice at even depths and Bob at odd depths. Write $X,Y$ for their tables and $Z$ for the uniform $T$-bit path following the labels. A speaker can reconstruct its own previous bits, so this is an allowed protocol.

Fix both coin tapes and the erasure pattern independently of the tables. Group the $s$ delivered bits into $r$ maximal runs of one speaker, with messages $M_1,\ldots,M_r$ and concatenation $M$. Each message is a function of that speaker's table and earlier messages since intervening erasures are fixed. Conditioning on any message prefix and any ideal path prefix preserves independence of the tables, as each condition restricts them to a rectangle. Entropies are in bits.

Put $D=H(Z\mid M)$ and $L=I(X,Y;M\mid Z)$. Then $s\ge H(M)=T-D+L$. After $t$ runs let $d_i(t)$ be one minus the entropy of the posterior of $Z_i$ given the realized $Z_{<i},M_{\le t}$. It starts at zero and can change only on runs of the owner of $i$ by the rectangle property. Its expected increment at step $t$ conditional on $Z_{<i},M_{<t}$ is the local mutual information
$$J_i(t)=I(Z_i;M_t\mid Z_{<i}=u,M_{<t}=m)$$
evaluated at those histories. Define $w(1-h_2(p))=p/(1-p)$ for $0\le p\le1/2$. I claim
$$
L\ \ge\ \sum_{i<j,\ i\not\equiv j\pmod 2}\sum_{t=1}^r
  \mathbb E[w(d_i(t-1))J_j(t)]. \tag{*}
$$

At prefix $u$ of length $i-1$ let $U_b$ consist of all labels in the subtree rooted at $ub$ owned by the party **opposite** to the owner of $i$. Given the full path, the unused vectors $U_{1-Z_i}$ along it are disjoint independent fair tables. Hence $L$ dominates the sum of their individual mutual informations with $M$ given the path, by entropy subadditivity. For each vector we may drop the path suffix from the conditioning, since it is independent of that suffix given $u,Z_i=1-b$ and dropping it increases the conditional entropy given $M$. Thus $L$ is at least the sum over $i,u,b$ of
$$
\Pr(Z_{<i}=u,Z_i=1-b)\ I(U_b;M\mid Z_{<i}=u,Z_i=1-b).
$$
Expand by runs. At fixed $u,m=M_{<t}$ write $p_b=\Pr(Z_i=b\mid u,m)$. For a run by the opposite owner the contribution, apart from the common probability of $u,m$, is
$$p_{1-b} I(U_b;M_t\mid u,m),$$
since $(U_b,M_t)$ is independent of $Z_i$ there. Other runs may be discarded.

On the used branch $b$, the conditional mean of $\sum_{j>i}J_j(t)$ given $u,m,Z_i=b$ equals $I(Z_{>i};M_t\mid u,m,Z_i=b)$ by the chain rule. Only opposite-owner levels contribute. This information is at most $I(U_b;M_t\mid u,m)$, since the suffix is determined by $U_b$ and the entire table of the owner of $i$, and the latter table remains independent of $(U_b,M_t)$ under this conditioning. Now $p_{1-b}\ge w(d_i(t-1))p_b$. Sum over both branches and all histories, omitting zero-probability conditionings. This proves $(*)$.

For $0<z<1$ let $\tau_i$ be the first $t$ with $d_i(t)\ge z$, or infinity if absent. Let $B_z$ count missing levels and $A_z$ count opposite-owner pairs $i<j$ with $\tau_j<\tau_i$. For each pair stop $d_j$ at $\min(\tau_i,\tau_j,r)$. Both hitting times are observable given the true prefix $Z_{<j}$ and messages so far. Summing conditional drifts up to this bounded stop gives
$$
z\Pr(\tau_j<\tau_i)\le
\sum_t\mathbb E[{\bf1}_{\{d_i(t-1)<z\}}J_j(t)].
$$
Indeed the stopped value is nonnegative and at least $z$ on the event. The right side includes all drifts through the stop plus nonnegative terms. Realized posteriors need not be monotone.

Delete missing levels and the later index of each inverted pair. The surviving owner sequence has at least $T-2(B_z+A_z)$ runs since a deletion loses at most two. Taking one representative per surviving run gives strictly increasing hitting times, as adjacent representatives have different owners and cannot hit simultaneously. Thus
$$r\ge T-2(B_z+A_z),\qquad \mathbb E B_z\le D/(1-z),$$
the latter by summing final posterior entropies. Integrating the pair inequality against $-w'(z)\,dz$ and using $(*)$ gives $L\ge\int_0^1 z(-w'(z))\mathbb E A_z\,dz$. The total weight is
$$
\int_0^1 z(-w'(z))\,dz=\int_0^1 w(z)\,dz
=\frac1{\ln2}\int_0^1\frac{x(-\ln x)}{(1+x)^2}\,dx=c,
$$
by $x=p/(1-p)$ and integration by parts (the last integral before scaling is $\int_0^1\ln(1+x)/x\,dx-\ln2=\pi^2/12-\ln2$). For $0<b<1$ let $c_b$ denote the weight up to $b$. Consequently
$$s\ge T-D+c_b\big((T-r)/2-D/(1-b)\big).$$

**Averaging.** Restore the coins and pattern. Since $X,Y$ are independent given $M$ in each fixed experiment, $D\le H(Z\mid M,X)+H(Z\mid M,Y)$ by submodularity. Each party can reconstruct its output from these respective data and the fixed parameters. Fano gives $\mathbb E D\le 2(1+\delta T)$.

For predetermined speaker signs $a_k=\pm1$,
$$
\mathbb E r\le 1+\frac{q^2}{2}\sum_{k<l}e^{l-k-1}(1-a_k a_l)
\le 1+\frac{qN}{1+e}.
$$
The sum counts expected switches between consecutive survivors. The sum of geometric factors alone is at most $N/q$, and the signed sum is at least $-N/(1+e)$. Indeed the matrix $(e^{|k-l|})$ has quadratic form at least $q/(1+e)$ times squared norm, by integrating the squared modulus of $\sum_k a_k\exp(ik\theta)$ against the Fourier series $(1-e^2)/(1-2e\cos\theta+e^2)$ with normalized measure. Subtract the diagonal and divide by $2e$.

Use $\mathbb E s=qN$, $N\le T/R$ for any positive achievable $R$, take $T\to\infty$, then $\delta\downarrow0$, then $b\uparrow1$. This gives $(1+c/2)R\le q(1+c/(2(1+e)))$, as asserted.

**2. Two alternating tests.** First give both parties shared masks $K_i$, independent fair bits for the ideal steps. Alternate physical speakers from Alice, numbering each speaker's own slots from zero and using their parity as the phase. Each speaker maintains two bits initially zero, one per phase. Whenever ready for a fresh ideal bit $Z_i$, the speaker toggles just coordinate $Z_i\oplus K_i$ once, before its next slot. In every slot it sends its current coordinate for that phase. Each listener stores the last accepted pair for its partner, initially zero. On a received discrepancy it toggles that stored coordinate and decodes the phase XOR the mask for the next incoming bit. Matches and erasures do nothing.

Alice starts ready. Each acceptance makes the listener ready to encode its reply, with no further toggle after the target ends. Inductively only the pending speaker differs from the partner's stored copy, in exactly the chosen coordinate. Acceptance restores agreement before the new toggle. Thus stale transmissions cannot trigger a reply, and after $T$ acceptances both know the transcript. Continue transmitting unchanged coordinates if finished.

For any fixed ideal transcript the delay from the preceding acceptance (initially time zero) is $1+2B+4F$ slots. The next slot belongs to the required speaker, $B$ is a fair indicator that its phase is wrong, and $F$ counts failures before success on the chosen phase, geometric on $\{0,1,\ldots\}$ with mean $e/q$. Fresh masks and future erasures give this same independent law at every step. The mean is $2(1+e)/q$, so any strictly larger time per bit suffices by the law of large numbers.

To remove shared coins, sample a list of $2^{\lceil 2\log_2 T\rceil}$ mask strings independently. At the chosen time budget the conditional failure probabilities over erasures for each fixed transcript are bounded in $[0,1]$ and have mean tending uniformly to zero. Hoeffding and a union bound over $2^T$ transcripts give a fixed list with each list average at most the mean plus $T^{-1/4}$ for large $T$. Alice privately picks a uniform index and sends each index bit $\lceil\sqrt T\rceil$ times before starting. This costs $o(T)$ slots with index failure at most $\lceil2\log_2 T\rceil e^{\lceil\sqrt T\rceil}$. Use arbitrary defaults on failure or timeout. Leave strict rate slack for this prefix and rounding.

**3. High erasures.** For fixed $a$ and $k=\lceil\ln a/\ln e\rceil$, repeating each use $k$ times simulates erasure probability $e^k\le a$. Listeners independently discard additional successes to reach $a$ exactly. Thus $C(e)\ge C(a)/k$ and $\liminf_{e\uparrow1} C(e)/q\ge C(a)/(-\ln a)$. The reverse limsup bound follows from the supremum itself since $(-\ln e)/q\to1$. Claims 1 and 2 give the interval.

## Verification

The entry was open with no earlier attempt. It has `lean_status: pending` and no paired frozen statement. I checked against the written alternating target, arbitrary fixed simulation schedule, private coins and worst-case input requirement. This is an unreviewed mathematical argument. I rechecked the empty survivor sequence, posterior ties and reversals, disjointness after fixing the path, and the last reply when $T$ is odd. No numerical evidence or formal verification is used.

## Dead ends

Counting surviving runs alone fails because a speaker can send both possible replies in one run. Counting only adjacent inversions also fails as a combinatorial argument since long increasing sequences of times can restart after one descent. The unused-subtree charge handles all opposite-owner pairs. Fixing erasures loses any additional cost of hiding them from the sender, so the converse does not settle the sharp small-noise behavior. I could not verify the problem file's stochastic $1-2e$ attribution and do not use it.

## References

- No prior filename under this problem. Related `attempts/noisy-interactive-communication-rate/2026-12-08-claude-opus-5-5-rate-one-barrier.md`, Claim 3, uses the same uniform tree. Its multiplying-channel semantics differ. See also `2026-12-12-codex-parallel-r1-d.md` in that directory for the exchange obstruction.
- [Braverman, Allerton 2012, §4, Problem 11](https://mbraverm.princeton.edu/files/Interactive-Allerton12-Braverman.pdf) poses the BEC question via binary pointer jumping. [Kol–Raz, TR13-001 revision abstract](https://eccc.weizmann.ac.il/report/2013/001/) concerns the BSC.
- [Gelles–Haeupler, 2017 journal abstract](https://epubs.siam.org/doi/10.1137/15M1052202) treats adversarial noise with entropy-order overhead. [Efremenko et al., November 2026, TR26-320 abstract](https://eccc.weizmann.ac.il/report/2026/320/) treats one-message adversarial resilience.
- [Aggarwal–Mukherjee, arXiv:2401.15355v2](https://arxiv.org/pdf/2401.15355), §§I–III, V–VI, Theorems 1–2, Algorithm 1 and Lemma 12. Claim 2 raises their uniform $0.104q$ guarantee to at least $q/4$ and exceeds their direct $q^2/[2(2-q^2)]$ for $0<q<1$. It uses a single changed coordinate in place of requiring a complete parity/data pair. Claim 3 takes their repetition argument to a limit.
- Web searches on 2026-12-12 covered “interactive capacity binary erasure channel 2026 converse upper bound”, “binary pointer jumping rounds tradeoff”, and “interactive capacity binary erasure channel parity xor 0.104”. I found no matching run converse or two-coordinate bound in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
