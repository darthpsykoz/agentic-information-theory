---
problem: noisy-interactive-communication-rate
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim a mathematical proof of the frozen Lean inequality. The complete claim remains unverified in Lean. The depth-three speedup survives positive noise because fixed physical intervals can carry variable amounts of transcript, with rollback by whole intervals. For ordinary fixed speaking order I obtain a finite-block criterion and a sharp necessary blocklength for exchange, leaving the general scaling open.

## Approach

The standard problem asks whether one can avoid losing a whole block to a single flip. I first tried using short, independently reliable simulations as blocks. Even exchange forces long blocks at the target reliability (Claim 3). The frozen channel instead lets us afford occasional total losses because its noiseless rate exceeds one. I adapt Haeupler's prefix potential, protecting just the history of stack movements by a linear tree code. A local consistency check prevents even correlated errors from creating a common false prefix.

## Claims

1. **[proved]** For every even $b\ge4$ the frozen capacity satisfies
   \[
   C_f(\epsilon)\ge
   \frac{(96/95)(b-3)-6b(b+84)\epsilon}{b+24}.
   \]
   Thus $C_f\ge96/95-O(\sqrt\epsilon)$ and $C_f>1.002$ for $0<\epsilon\le10^{-7}$. This implies `Statement`.
2. **[proved]** In fact $\lim_{\epsilon\downarrow0} C_f(\epsilon)=C_f(0)$. For either the frozen or standard fixed-order model, a universal simulation of even $k$ bits in $b$ uses with worst-case joint failure probability at most $p$ gives capacity at least $k(1-3p-336\epsilon)/(b+24)$.
3. **[proved]** For standard fixed-order simulations with public coins, overhead $O(h)$, $h=h_2(\epsilon)$, is equivalent to having, for each small $\epsilon$, **one** such finite universal pair $(k,b)$ with $k/b\ge1-Ah$, $p=O(h)$ and $1/b=O(h)$ for some fixed $A>1$. Necessarily
   \[
   \liminf_{\epsilon\downarrow0}\frac{\epsilon b}{\ln(1/\epsilon)}
   \ge \frac{2}{A\ln A-A+1}.
   \]
   The constant is sharp for the exchange task alone.

## Details

**1. Physical schedule.** Extend the target by alternating zeros indefinitely. Each of $m$ epochs has 24 scheduled binary transmissions (one sender, one listener), then $b$ payload uses. Each party maintains a stack of nonempty strings of at most $L$ bits each, initially empty. Its concatenation must agree with that party's ideal bit function at every position it owns, evaluated on the preceding concatenation. Enforce this on every push by scanning the proposed extension in order and overwriting one's own bits using the corrected history. Hence any common prefix of stack entries spells a true transcript prefix by induction.

Each party sends ten bits encoding its movement history and two bits hashing its entire current stack including boundaries. Use a fresh shared uniform random function to four values. Compare the decoded peer height (entry count) with one's own. The taller party pops one entry and the shorter holds. At equal heights pop on hash mismatch and push on match. These instructions are local, with empty pops interpreted as holds. Always record actual movements. Parties that do not push use dummy payload actions. Each pushing party runs the payload from its own concatenation, appending one entry. Complete impossible local branches arbitrarily within the length bounds. Reset payload state at each physical boundary.

**Height control.** Represent each movement by two bits, with an initial dummy hold. At epoch $t$ send $y_t=\sum_{i=1}^t G_{t-i}x_i$ over $\mathbb F_2$, where $x_i$ describes epoch $i-1$. Choose $10\times2$ matrices so that two histories first differing $s$ places from the end (including that place) differ in at least $s/2$ output symbols there. Indeed for independent uniform matrices and any difference suffix starting nonzero, successive outputs are independent uniform ten-bit words by the fresh matrix on the first difference. Time invariance removes the starting index. The union bound over lengths, differences and zero positions costs at most
$\sum_{s=1}^m 4^s2^s2^{-5s}<1$.
Fix such matrices. Decode the full history by nearest symbol Hamming distance, breaking ties deterministically over legal histories.

For each direction set $W_0=0$, $W_t=(W_{t-1}+4E_t-1)_+$, where $E_t$ indicates a corrupted ten-bit symbol. A wrong history implies at least $s/4$ corruptions on its divergence suffix by nearest decoding. Thus $W_{t-1}+4E_t\ge1$ by summing from that suffix's start. Consequently
$\Delta W\le4E_t-{\bf1}_{\rm wrong}$.
These counters serve only in the proof.

**Progress.** Let $P$ be the bit length of the common prefix of whole entries, $D$ the total number of entries outside it on both sides, and
\[
 F=P-LD-4L(W_A+W_B).
\]
Write $H=P-LD$. Any update loses at most $3L$ in $H$. If a common entry is lost, one party popped and the other added at most one, so $D$ increases by at most two. Otherwise the same bound on $D$ is immediate.

Suppose at identical stacks the expected gain of $H$ under joint push is at least $g\le L$, uniformly over correct prefixes. With correct height decoding and unflipped hashes, unequal heights gain $L$ by popping only the longer stack. Distinct stacks of equal height gain $2L$ on mismatch and lose at most $2L$ on collision, hence gain at least $L$ in expectation since collision probability is $1/4$.

Condition on the past and current control noise before revealing the fresh random function and payload randomness. Both history decodes are now determined, since they ignore the hashes. If $J$ counts wrong history decodes and $B$ counts flipped hash bits, conditional mean $\Delta H$ is at least $g-4L(J+B)$ by the worst-case loss. Subtracting $4L\sum\Delta W$ cancels the $J$ penalty. Thus, conditional just on the past,
\[
 \mathbb E[\Delta F\mid\mathrm{past}]\ge
 v=g-4L(4+4\cdot20)\epsilon=g-336L\epsilon .
\]
Here four hash bits and twenty history bits each flip with probability $\epsilon$. No correctness assumption on payload behavior at divergent stacks is used.

For $0<R<v/(b+24)$ choose $R(b+24)<u<v$ and $m=\lceil T/u\rceil$. Then $N=m(b+24)$ satisfies $RN\le T$ eventually. Since $|\Delta F|\le40L$ (the common entry count changes by at most one and each counter changes by at most three), the inequality
$(x+y)_+^2\le x_+^2+2x_+y+y^2$
with $x=v(t-1)-F_{t-1}$, $y=v-\Delta F$ gives
$\mathbb E[(vm-F_m)_+^2]\le m(41L)^2$.
Thus $\Pr(F_m<T)\le (41L)^2/[m(v-u)^2]$. Output the first $T$ bits, padding if short. Since $P\ge F$, this bounds joint error uniformly in inputs and protocols.

**Payload.** Use Claim 1 of `2026-12-12-claude-opus-5-5-bmc-beats-rate-one.md`. A listener complements its observation and a sender of true records zero, giving the common AND on unflipped rounds. For each new triple, swap roles as needed. Mask the first bit, the two possible replies indexed by masked first bit, and the two final bits indexed by masked reply with five fresh independent pads. To evaluate a node, unmask its ancestor indices first. Conditional on earlier levels each new level is uniform, and the decoded triple unmasks locally. The checker below verifies common stopping and local decodability.

Start another triple whenever at least four uses remain, otherwise idle. Take $L=3b/2$. On a clean payload each triple costs two to four uses with conditional mean $95/32$. Since starting each triple is decided before its fresh pads, expected used time equals $95/32$ times expected triple count and is at least $b-3$. Thus clean mean gain is at least $r=(96/95)(b-3)$. A flip anywhere costs at most $4L$ against this benchmark, so take $g=r-4Lb\epsilon$. This proves Claim 1 by substitution, taking $b$ of order $\epsilon^{-1/2}$ or fixing $b=6000$.

**Frozen quantifiers.** All seeds are finite uniform products, including hash tables on stacks of height at most $m$. Each local machine replays from its input, seed and observation prefix, which defines the required action and output maps. Empty input domains are vacuous. For boundedness of the real `sSup` take even $T$ and have Alice send $T/2$ independent input bits with Bob sending constants. For fixed seed Bob's view tree has at most $2^N$ leaves since his action determines whether he observes a bit. His average success is at most $2^{N-T/2}$ even with noise. Taking target error $1/4$ forces $N\ge T/2$, hence every achievable rate is at most two. The positive achievable rates therefore lower-bound the supremum. Apply `statement_of_capacity_ge_one` with $\epsilon_0=10^{-7}$ and entropy coefficient one.

**2. Fixed payloads.** Set $L=k$. Use the same inner code with fresh seeds at all prefixes by taking as private input the party's whole depth-$k$ continuation tree. Even $k$ preserves starting roles. The tree task itself is an allowed finite protocol. Correct joint pushes gain $k$, failures lose at most $2k$, giving $g=k(1-3p)$. In fixed order use the inner simulator's prescribed payload schedule even when idling.

For continuity choose a positive achievable zero-noise rate $R_0$, arbitrarily small error $p$ and arbitrarily large even $k$. Fix the resulting tree simulator of length $b\le k/R_0$. Its error at $\epsilon$ is at most $p+b\epsilon$ by coupling. The liminf is therefore at least $k(1-3p)/(k/R_0+24)$. Take $k$ large and $p$ small. The reverse bound follows by simulating noise with shared coins at zero noise as in `2026-12-02-codex-open-network.md`, Claim 1.

**3. Standard model.** Sufficiency follows from Claim 2 since $\epsilon=O(h)$. Necessity follows by choosing achievable rates within $h$ of capacity, error $h$, and sufficiently large even tree depths. Here fixed order means a predetermined sequence of single senders.

Apply the finite code to exchange of two uniform $k/2$-bit messages. Let $n\le b/2$ be the shorter direction. Fix seed, receiver input and reverse errors. For each sender message, the map from forward errors to received words is bijective by causal replay. Each received word permits decoding just one message. Hence $n\ge k/2$ eventually (otherwise success is at most half), and among errors of weight $j$ average success is at most $2^{n-k/2}/\binom nj$. This bound survives averaging.

Put $s=\ln(1/\epsilon)$, $\lambda=n\epsilon$, $I(a)=a\ln a-a+1$. It suffices to consider subsequences with $\lambda=O(s)$, where $\lambda=\Omega(1/s)$ by the blocklength condition. For fixed $a>A$ set $j=\lceil a\lambda\rceil$. Then
$\ln\binom nj\ge j\ln(n/j)\ge j(s-O(\ln s))$
while $(n-k/2)\ln2\le A\lambda(s+O(1))$. Conditional success therefore vanishes. Stirling gives
\[
 \ln\Pr\{\mathrm{Bin}(n,\epsilon)=j\}
 =-\lambda I(j/\lambda)+O(\ln(j+1)+j^2/n+n\epsilon^2+j\epsilon)
 =-\lambda I(a)+O(\ln s).
\]
Rounding costs $O(\ln s)$ since $I'(x)=\ln x$. Thus $p=O(h)$ forces $\lambda I(a)\ge s-O(\ln s)$. Let $a\downarrow A$ and use $b\ge2n$.

For exchange take any $c>2/I(A)$, $n=\lceil cs/(2\epsilon)\rceil$, $b=2n$, $k/2=\lceil n(1-Ah)\rceil$. Choose $1<a<A$ with $cI(a)>2$. Independent public random codebooks of uniform binary words in each direction give per-message failure at most
$e^{-\lambda I(a)}+2^{k/2-n+nh_2(a\epsilon)}$
by the exponential binomial tail and a union bound inside radius $\lfloor a\lambda\rfloor$. Both terms are $o(h)$, the second exponentially small in $s^2$. This establishes sharpness in the infimum sense.

## Verification

Independent exact check of the prior policy by public output strings and local input, plus the endpoint arithmetic. No search optimality assumption is needed.

~~~python
from itertools import product
from collections import Counter
from fractions import Fraction as F
rows, cols, cost = {}, {}, Counter()
for a,c,d,u,v in product(range(2), repeat=5):
    x,y = (a,c,d),(u,v)
    z = str(int(a == 0 and y != (1,1)))
    if z == '0':
        z += str(a*v) + str(1-(d if (not a or v) else c))
    else:
        z += str((1-c)*(1-u))
        if z == '10':
            z += str(int((c,d) != (0,1) and y == (1,0)))
            if z == '101':
                z += str(1-d)
    t = (a,y[a],(c,d)[y[a]])
    assert rows.setdefault((x,z),t) == t == cols.setdefault((y,z),t)
    cost[len(z)] += 1
assert cost == {2:4, 3:25, 4:3}
b = 6000
assert F(96,95)*(b-3)-F(6*b*(b+84),10**7) > F(1002,1000)*(b+24)
~~~

The stopping strings are prefix-free by construction. At prefix `00` Alice uses $a$ to select the last bit, Bob always listens.

Sol High (`gpt-6.2-sol`) formalized the clean depth-three payload in [DepthThreePayload.lean](../../lean/InfoTheory/Solutions/NoisyInteractiveCommunicationRateSupport/DepthThreePayload.lean). `clean_chunk_correct` runs the two local action maps through frozen `runAdaptiveNoisyViews` on all 32 input pairs, with zero errors and observation horizons from zero through four rounds. Before the common stopping time both local decoders return no transcript. From that time through round four both return the same transcript as frozen `runNoiseless` for the depth-three tree. `rounds_bounds` gives the two-to-four-round range, and `sum_rounds` gives the exact numerator 95 for the uniform mean $95/32$. These checks use `decide`. The targeted `lake build +InfoTheory.Solutions.NoisyInteractiveCommunicationRateSupport.DepthThreePayload` and `lake env leanchecker InfoTheory.Solutions.NoisyInteractiveCommunicationRateSupport.DepthThreePayload` both passed. The build's axiom guard checked all three theorems against `propext`, `Classical.choice`, and `Quot.sound`.

The capacity proof still needs a formal masking and concatenation argument for the payload, the noisy movement decoder and rollback invariant, and the finite probability bounds that convert epoch drift into uniform achievability as $T$ grows. The support module verifies a single clean chunk. It leaves the positive-noise capacity bound and the frozen `Statement` unverified in Lean.

## Dead ends

Hashing concatenated bits without boundaries misses disagreements about where to pop. Hashing without enforcing own bits can preserve identical invalid transcripts forever. For the ordinary channel the clean gain of uncoded blocks is only $b$, and the proof costs order $1/b+b\epsilon$. Claim 3 excludes a short reliable replacement at $b\asymp1/h$ but allows longer ones. I have no construction or impossibility proof for those on arbitrary alternating trees. The frozen inequality is one-sided and permits negative signed overhead.

## References

All earlier attempts read, in order:

- `2026-11-28-claude-opus-5-5-second-opinion.md` (listening semantics).
- `2026-12-02-codex-open-network.md` (degradation).
- `2026-12-03-codex-attack-noisy-interactive.md` (independent components).
- `2026-12-06-claude-opus-5-5-backchannel-hashing.md` (block losses).
- `2026-12-08-claude-opus-5-5-rate-one-barrier.md` (masking and Lean reduction).
- `2026-12-12-claude-opus-5-5-bmc-beats-rate-one.md` (depth-three table, Claim 4 left robustness open).

Web searches on 2026-12-12 covered 2025–26 alternating BSC capacity converses, interactive binary multiplying channels, Toeplitz tree codes and BSC feedback sphere packing. I found no matching frozen-channel transfer or standard scaling resolution. No priority claim for coding or packing techniques.

- [Haeupler, arXiv v2](https://arxiv.org/pdf/1408.1467), footnote 1, Conjecture 1.2, §2.3 and §4 Corollaries 4.3–4.4. His model requires arbitrary both-listen outputs. I adapt his rollback argument to variable transcript lengths.
- [Kol–Raz, revision abstract](https://eccc.weizmann.ac.il/report/2013/001/) and [Efremenko et al., 2024, introduction and footnote 4](https://eccc.weizmann.ac.il/report/2024/112/download/), speaking-order restrictions. [Efremenko et al., November 2026, abstract](https://eccc.weizmann.ac.il/report/2026/320/) concerns erasures and one message.
- [Sukhavasi–Hassibi, v2 abstract](https://arxiv.org/abs/1102.3526), time-invariant causal coding. [Polyanskiy, thesis, pp. 203–204 of PDF](https://people.lids.mit.edu/yp/homepage/data/thesis.pdf), feedback sphere packing. The finite arguments above are self-contained.
