---
problem: oblivious-transfer-capacity-bsc
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For passive string OT I obtain $h(p)-O(p)\le C_{\rm OT}(\mathrm{BSC}(p))\le h(p)$ as $p\downarrow0$, with $h$ binary entropy in bits. I also get a sharp asymptotic for the loss in Suda–Watanabe (11) optimized over block size. The exact capacity at any interior point remains open here.

## Approach

I tried to attain the conditional entropy converse by putting **every** nonzero noise block on the unchosen side. The difficulty is to certify clean blocks without revealing which side Bob tests or spending a location index per error. I alternate which choice actually tests, adding dummy stops so that even after a stop some blocks remain available for tests in the opposite direction. Alice compresses each parity across many blocks using the error probability on the testing side.

## Claims

1. **[proved]** For any integer $m\ge1$ with $d=1-(1-p)^m\le1/4$,
   $$
   C_{\rm OT}(\mathrm{BSC}(p))\ge h(p)-\frac{h(d)+2d}{m(1-2d)}.
   $$
   In particular $C_{\rm OT}=h(p)-O(p)$ and $C_{\rm OT}/h(p)\to1$ at zero.
2. **[proved]** With $L=\log_2(1/p)$, the supremum of the recursive rates in Suda–Watanabe (11) over dyadic block lengths is $h(p)-\tfrac12 p\log_2 L+O(p)$. Thus Claim 1 eventually beats that entire formula. This comparison excludes other interactive modifications.

## Details

**1. Ideal block procedure.** Alice sends independent fair bits. Write $Y=X\oplus E$ on a block of length $m$. First imagine Bob can read selected parities of $E$ exactly. A public tree starts with testing choice $a=0$. At each node, conditional on its public history, maintain the following two laws.

- If $B=a$, the noise law $P$ has nonzero mass $u\le d$ (meaning $P(E\ne0)=u$).
- If $B\ne a$, Bob has a private reserve event of probability $r\ge1/2$ on which the conditional noise law also has nonzero mass at most $d$. Initially the reserve is everything.

Choose a deterministic list of linear parity checks for $P$. Among remaining nonzero vectors choose a check hitting at least half their mass (average over uniform linear forms), continuing on the zero branch until only zero remains. Each useful check increases rank, so at most $m$ suffice. Let $J$ be the first hit, or $\infty$ for zero. Conditional on nonzero noise, $\Pr(J>j)\le2^{-j}$, so
$$
H(J)\le h(u)+2u
$$
by the unary code for finite $J$. An empty list is allowed.

For $B=a$, at check $j$ given survival let $q_j$ be the hit probability. The surviving law is $P$ conditioned on all preceding checks being zero because the extra coins below are independent. Thus $q_j\le d$. Stop on a hit, and on a miss stop with probability $q_j/(1-q_j)$. Announce only stop or continue. With $T$ the resulting stop index ($\infty$ for no stop), $s=\Pr(T<\infty)\le2u$ since each finite stop is half real hits and each real hit requires nonzero noise.

For $B\ne a$, ignore the checks. On the reserve draw each finite $T=j$ with probability $\Pr_a(T=j)/r$ using fresh coins independent of the noise, and otherwise take $T=\infty$ (always so outside the reserve). This is feasible since $s\le2d\le r$. Announce the same sequence of continue/stop signals prescribed by $T$. The public laws match exactly.

If $T=\infty$, give the block label $a$. For $B=a$ it is certainly clean. At a finite stop interchange testing choices and recurse. The new tester has the former reserve law, since its sampling within the reserve was independent of noise. The new simulator uses as reserve the event that the stop was a miss, of conditional probability exactly $1/2$. Its noise law is $P$ conditioned on zeros through check $j$, hence still satisfies the bound. This proves the invariant, including on repeated switches. After $K$ finite stops drop the block, with probability at most $(2d)^K$.

**Implementing the checks.** Fix $m,K$ and use $N$ independent blocks with one common choice. Bob can pre-sample independent coins for every block and possible decision. In the ideal procedure conditional on either choice the public paths are iid with identical law, independent of Alice's bits and coins. At each check of each node let $w$ be the public probability of reaching that check. Across the corresponding blocks Alice sends a random binary linear hash of her vector of check bits of length $\lceil N(w h(q_j)+\eta)\rceil$, with a fresh independent public matrix (generate $N$ columns in advance and restrict to reached indices). Bob on the testing side subtracts the hash of his check bits and decodes the error vector. The simulator ignores the hash. Bob reports the stopping decisions per block before proceeding, in a fixed tree traversal.

In the ideal history, conditional on the reached indices, the tester's errors at this check are independent Bernoulli $(q_j)$, since membership uses only that block's previous path. The count concentrates exponentially around $Nw$. For positive $w$, except with exponentially small probability the error vector lies in a typical set of size at most $2^{N(w h(q_j)+\eta/2)}$ by bounded iid information concentration (deterministic cases immediate). Decode by unique matching there, with a fixed fallback. The collision probability is at most $2^{-N\eta/2}$. Zero-probability branches can use arbitrary defaults. Coupling up to the first error and union bounding over the fixed finite tree gives exponentially small disagreement. This argument conditions on ideal paths, never on successful prior decoding. Alice's ideal full view including all hashes is choice-independent since the hashes are functions of her bits, matrices and paths.

Within one node, the sum of survival probabilities times $h(q_j)$ is at most $H(J)$ by the chain rule for first hits, since extra stops only reduce survival. Summing over nodes, the expected number visited is at most $1/(1-2d)$. For dropped blocks Alice additionally sends their raw bits, padded to a fixed budget of $m\lceil N((2d)^K+\eta)\rceil$ bits, aborting on overflow (exponentially unlikely by concentration). Thus excluding independent seeds and final ciphertexts her total fixed reply budget $b$ satisfies
$$
b/N\le (h(d)+2d)/(1-2d)+m(2d)^K+O_{m,K}(\eta)+o(1).
$$

**Full-view secrecy.** Let $Z_i$ concatenate Alice's blocks labelled $i$, padded with zeros to $Nm$ bits. Send each string XORed with a fresh public independently seeded two-universal hash of $Z_i$ to the target length $\ell$. Bob knows $Z_B$ from $Y$ and the labels except on the exponentially rare failures. The final messages preserve ideal choice privacy, hence actual $I(B;V_A)\to0$ by coupling and continuity of conditional entropy for binary $B$.

Fix $B$, all Bob coins, the independent check matrices and $Y$. Before replies, $X$ is translated iid noise. Discard the exponentially unlikely outcomes with conditional probability above $2^{-Nm(h(p)-\eta)}$, and all failures including aborts, retaining a subdistribution. Given Alice's $b$ reply bits, Bob's feedback and labels are deterministic with these fixed data. On retained outcomes $Z_{1-B}$ and the replies determine all $X$, since selected blocks equal $Y$ and drops were sent. Thus the average guessing probability for $Z_{1-B}$ including replies is at most $2^{b-Nm(h(p)-\eta)}$ on this subdistribution, by summing the maximum mass over reply strings. The selected pad is already computable. For $\ell\le Nm(h(p)-\eta)-b-N\eta$, hashing gives exponentially small variation from an independent uniform unchosen pad given the view before encryption and both seeds. Indeed for each side value with masses $p_z$, the expected squared deviation of hashed masses from their uniform split sums to at most $\sum_z p_z^2$ by pairwise collision, so Cauchy–Schwarz gives variation at most half the square root of $2^\ell$ times average guessing probability. Restoring discarded mass costs exponentially little. Independent uniform messages and conditional entropy continuity now give $I(S_{1-B};V_B\mid B)=o(1)$ even for linear $\ell$.

Take $N\to\infty$ first (ignore incomplete blocks), then arbitrarily small margins and arbitrarily large finite $K$. For small $p$ use $m=\lfloor1/(4p)\rfloor$ and $d\le mp$. Rao–Prabhakaran Theorem 1 with $Q=X$ gives the upper bound $H(X\mid Y)\le H(E)=h(p)$ per use, also under the stronger privacy here.

**2. Accounting for the recursive parity formula.** Write $m=2^k\ge2$ and follow the zero branch of the polar checks in (11). With hit probability $e$ at a step and conditional noise entropies $H_1,H_0$, the step earns $e(H_1-H_0)$ bits per surviving block and retains fraction $1-2e$. These entropies equal the input equivocations because the input is uniform on the checked subspace and the output is uniform on the corresponding coset for each compatible noise vector. Subtracting the earnings and retained entropy $(1-2e)H_0$ from incoming noise entropy leaves
$$
h(e)+2eH_0.
$$
Therefore the deficit from $mh(p)$ is the sum of these losses weighted by survival plus residual entropy weighted by final survival.

At the first step put $x=mp$, $e=(1-(1-2p)^m)/2$. Then $x/(1+2x)\le e\le x$. Even noise has expected weight $mp[1-(1-2p)^{m-1}]/[2(1-e)]$, so
$$
H_0/m\ge c p\min(x,1)L-O(p)
$$
for absolute $c>0$, by averaging negative log noise probabilities and adding $\log_2(1-e)/m\ge-O(p)$ (use $m-1\ge m/2$). For $x\le1$, $h(e)/m\ge p\log_2(1/x)-O(p)$ since $x\log(1/x)$ is bounded. The first loss alone thus costs at least $p(\tfrac12\log_2 L-O(1))$ per use by minimizing $\log_2(1/x)+c' x^2 L$ for some $c'>0$. For $x>1$ the weight term alone suffices.

Conversely choose dyadic $m$ with $1/(2\sqrt L)<x\le1/\sqrt L$. The first flag costs $h(e)/m\le p(\tfrac12\log_2 L+O(1))$. The following estimates are per original block. All checks are allowed for small $p$ since zero noise alone has probability at least $1-x$. After the first check every surviving law conditions on an event containing zero and excluding weight one. Its entropy is $O(x^2 L)$ by averaging self-information (expected weight on weight at least two is at most $m(m-1)p^2$, and the zero-noise self-information is $O(x)$, absorbed here). The sum of subsequent hit probabilities is $O(x^2)$ by disjoint first hits and conditioning denominators at least $1-x$. Thus all $2eH_0$ terms together cost $O(x^3 L)=O(x)$.

The remaining weighted flag entropies are bounded by the entropy of the first later hit given even parity, by the chain rule since $1-2e\le1-e$. Reveal first whether weight is zero, two or larger, costing $O(x^2\log(1/x))$. For weight two the first distinguishing polar column has index $1+2^j$ where $j$ is the least significant differing bit of the two zero-based row indices (the matrix entry is one exactly for column bitsets contained in row bitsets). Its entropy is bounded by a constant via unary coding since the rows are uniform distinct and agreement on the lowest $t$ bits has probability at most $2^{-t}$. Weight at least four has probability $O(x^4)$ by the fourth factorial moment and costs at most $\log_2 m$ further bits on that event. Together this is $O(x)$, including the possibility of no hit. Finally the last unchecked dimension leaves only zero and the all-ones vector (the polar matrix is self-inverse with last row all ones), so residual entropy is at most $h(p^m/(1-x))=o(x)$. Dividing by $m$ proves the comparison.

## Verification

First attempt, no prior filenames. The problem is open with `lean_status: pending` and no paired frozen statement found. This is an unverified mathematical argument only. I checked the two choice laws separately, including conditioning after dummy stops, empty lists, equality $2d=1/2$, and the need to charge dropped blocks. No numerical estimates are used. The comparison is with the displayed recursive formula, without a priority claim over all protocols.

## Dead ends

The direct entropy-matching attempt stalls because compressed check replies can still leak information about the unchosen blocks. Claim 1 charges their full length. In fact the converse itself precludes attaining $h(p)$ at fixed interior $p$. For biased inputs $Q=X$ gives $H(X\mid Y)<h(p)$ by dependence of $E$ and $Y$. At uniform input take $Q=X\oplus D$ with independent $D\sim\mathrm{Bern}(t)$. Then the objective in Rao–Prabhakaran (3) is $2h(p+(1-2p)t)-h(t)-h(p)=h(p)+O_p(t)-h(t)<h(p)$ for sufficiently small fixed $t>0$. The minimum of these two continuous bounds has a strict gap by compactness.

Simply pairing every hit with a simulated stop leaves no reserve on the real-hit side for the next switch. Publicly identifying all clean blocks would leave no entropy in their inputs given Bob’s outputs. The unrestricted tension sum in `hypotheses/oblivious-transfer-common-information-ceiling.md` also fails as a string converse since taking the auxiliary equal to Bob's ideal output costs only one choice bit regardless of string length.

## References

- Repository search for oblivious transfer and OT capacity found the related hypothesis above, including its separate one-bit refutation. No earlier attempt in this problem directory.
- Web searches for “oblivious transfer capacity” with BSC, 2026, small crossover, low noise, asymptotic, entropy, Suda and Watanabe. I found no matching alternating reserve argument in the sources checked.
- K. S. Rao and V. M. Prabhakaran, [A New Upperbound for the Oblivious Transfer Capacity of Discrete Memoryless Channels](https://arxiv.org/pdf/1405.2049), Definition 1 and Theorem 1. Their allowed leakage to Bob is weaker.
- S. Suda, S. Watanabe and H. Yamaguchi, [An Improved Lower Bound on Oblivious Transfer Capacity via Interactive Erasure Emulation](https://arxiv.org/abs/2401.14965), abstract and recursion as restated in (6)–(8) below.
- S. Suda and S. Watanabe, [An Improved Lower Bound on Oblivious Transfer Capacity Using Polarization and Interaction](https://arxiv.org/pdf/2501.11883), v2, Sections II–VI and Appendix A. Proposition 1 proves unbounded slope via fixed sizes. Section V's dummy feedback inspired the simulation here.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
