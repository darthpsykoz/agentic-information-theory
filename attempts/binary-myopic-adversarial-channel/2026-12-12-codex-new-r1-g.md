---
problem: binary-myopic-adversarial-channel
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Dey, Jaggi and Langberg already prove the deterministic $q<p$ reduction to omniscient coding. It implies $p_0(q)=\max\{1/4,q\}$, correcting the problem file. I give finite bounds covering equality, locate the transition for varying $q_n$ and determine a moderate-deviations exponent above it.

## Approach

Condition the simulated observation noise on meeting the hard budget. In the other direction, split a random code into independent parts to count decoding conflicts uniformly over observations and attacks, even when the observation shell exceeds the error ball by only a polynomial factor.

## Claims

Use the stated deterministic encoder and decoder, uniform messages and worst average error. Fix $0<p<1/2$. Write $t=\lfloor pn\rfloor$, $U=2^n$, $V=\sum_{i=0}^t\binom ni$, $A=A_2(n,2t+1)$, $W\sim\mathrm{Bin}(n,q)$, $\alpha=\Pr(W\le t)$ and $B=1-h_2(p)$. Let $P^*(M)$ be the infimum error for **at least** $M$ messages, and $a=\limsup_n n^{-1}\log_2 A$.

1. **[proved]** Every $M$ satisfies
   $$\frac{\alpha}{1+\alpha}(1-A/M)_+\le P^*(M)\le(1-A/M)_+.$$
   For fixed $q\le p$ capacity is the omniscient rate ($a$ along subsequences, the corresponding liminf if codes are required at all large lengths). The threshold is $\max\{1/4,q\}$, with zero capacity at the threshold.
2. **[proved]** For $q_n\in(0,1/2)$ and any $a<R<B$, $P^*(\lceil 2^{nR}\rceil)\to0$ iff $\sqrt n(q_n-p)\to+\infty$. In this case rates tending to $B$ are attainable. For fixed $q>p$ and fixed $0<\varepsilon<1$, the largest message count at error at most $\varepsilon$ has log base two
   $$nB+\tfrac12\log_2 n+O_{p,q,\varepsilon}(1).$$
3. **[proved]** If $\Delta_n=q_n-p\to0$ and $\sqrt n\Delta_n\to+\infty$, then for $a<R<B$,
   $$\lim_{n\to\infty}\frac{-\ln P^*(\lceil 2^{nR}\rceil)}{n\Delta_n^2}=\frac1{2p(1-p)}.$$

## Details

**Converse and threshold.** Call a message vulnerable if some allowed error fools the decoder on it. The others have disjoint radius-$t$ balls, so their number is at most $A$, even allowing duplicate inputs. For vulnerable fraction $v$ and worst error $\eta$, an independent attack drawn from the law of $N$ given $W=\mathrm{wt}(N)\le t$ shows
$$\Pr(g(Z)\ne m\mid W\le t)\le\eta.$$
Another attack uses a fixed witnessing error for $g(Z)$ if vulnerable, and zero otherwise. Since the conditioning event is independent of the message, $\eta\ge\alpha(v-\eta)$. Conversely protect $\min(M,A)$ messages by disjoint balls and sacrifice the rest. This proves the sandwich, including for larger message counts by monotonicity of the lower bound.

For $q<p$, $\alpha\to1$, and for $q=p$, $\alpha\to1/2$ by the central limit theorem. Thus vanishing error forces $M\le(1+o(1))A$. The exponent is unchanged on replacing $2t+1$ by $\lceil2pn\rceil$. Indeed either distance at length $n$ dominates the other at $n-k$ for fixed $2pk>2$, and fixing $k$ coordinates then deleting them costs at most a factor $2^k$.

For $p<1/4$ greedy deletion of radius-$2t$ balls gives rate at least $1-h_2(2p)>0$. For $p\ge1/4$ shorten by four coordinates. The remaining length $l=n-4$ satisfies $2d>l$ for $d=2t+1$. Summing unordered distances in the shortened code of size $L$ gives $dL(L-1)/2\le lL^2/4$, hence $A\le16L=O(n)$ when choosing the largest fiber. Combining with positive rate for $p<q$ (also proved below) gives the threshold.

**Uniform shell bound.** For an integer $K\ge1$ let $\lambda=KV/U\le1$. For all sufficiently large $n$ there exists a deterministic $K$-message code with
$$P_e\le 32\lambda+\Pr\left\{\binom nW<100nV/\lambda^2\right\}.$$
Draw independent uniform codewords and decode to any index within distance $t$ if possible. Fix $z$, an allowed error $e$, and a shell $S$ about $z$ of size $s=\binom nw\ge100nV/\lambda^2$. Write $T=Ks/U=\lambda s/V$. Count as bad each index $i$ with $x_i\in S$ and $x_i\oplus e$ within $t$ of some $x_j$, $j\ne i$.

Independently color indices red or blue by fair coins. For each bad index select one witness before coloring. If there are $b>0$ bad indices, the number of selected red-to-blue pairs has mean $b/4$ and is at most $b$, hence is at least $b/8$ with probability at least $1/7$.

Now fix the colors. Each blue point covers the fraction of $x\in S$ with $d_H(x\oplus e,x_j)\le t$. These fractions are independent, bounded by $V/s$, with sum of means at most $KV/U=\lambda$. The chance their sum exceeds $2\lambda$ is at most $\exp(-\lambda s/(3V))$. Here and below, for independent $[0,1]$ variables with total mean at most $u$, the chance of exceeding $2u$ in sum is at most $e^{-u/3}$ by Markov and $2^x\le1+x$ on $[0,1]$. Condition on blue points meeting the bound. The number of red indices in the covered part of $S$ has independent Bernoulli summands with total mean at most $2\lambda T$, hence exceeds $4\lambda T$ with probability at most $\exp(-2\lambda T/3)$.

Consequently $\Pr(b>32\lambda T)\le14e^{-100n/3}$ by the coloring argument. A union bound over at most $(n+1)4^n$ triples suffices. For the resulting code, conditional on $W=w$, every pair $(i,z)$ with $x_i\in S(z,w)$ has mass $1/(Ks)$. Summing the bound $32\lambda T$ over all $U$ observations gives error at most $32\lambda$ on each qualifying shell, even for a different error at every $z$. This proves the bound.

**Consequences.** For $\ln(1/\lambda)=o(n)$ set
$$k=\lceil C_p(\ln n+\ln(1/\lambda))\rceil.$$
All shells $t+k\le w\le n-t-k$ qualify for large enough $C_p$. Indeed $V=O_p(\binom nt)$ by a geometric sum, and successive binomial coefficients grow by a factor bounded away from one from $t$ to $t+k$ since $k=o(n)$. Use symmetry for the upper half. The upper excluded tail is exponentially small uniformly for $q\le1/2$.

Take $K=\lfloor U/(nV)\rfloor$. Then $k=O_p(\ln n)$, and $\sqrt n(q_n-p)\to+\infty$ makes the lower excluded tail vanish by Chebyshev. Conversely if the scaled gap is bounded above by $c$ on a subsequence, stochastic domination by $\mathrm{Bin}(n,p+c/\sqrt n)$ and the binomial central limit theorem give $\liminf\alpha\ge\Phi(-c/\sqrt{p(1-p)})>0$ there. Apply Claim 1 since $A/2^{nR}\to0$. For fixed $q>p$ instead take $K=\lfloor\varepsilon U/(64V)\rfloor$. Both tails vanish. Uniform independent errors in the ball give success at most $U/(MV)$ since each received word can correctly decode at most one message-error pair. Stirling's formula gives the asserted expansion.

**Moderate deviations.** Put $D_0=1/(2p(1-p))$, $r=n\Delta_n^2$ and $K=\lfloor(U/V)\exp(-2D_0r)\rfloor$. This exceeds $2^{nR}$ eventually and $k=O_p(\ln n+r)=o(n\Delta_n)$. The binomial Chernoff bound gives
$$\Pr(W<t+k)\le\exp[-nD((t+k)/n\Vert q_n)]=\exp[-(D_0+o(1))r]$$
by Taylor expansion of binary divergence in nats. The other two error terms are smaller. For the reverse bound restrict $\alpha$ to $np-\sqrt n\le W\le t$, of probability bounded below under $\mathrm{Bin}(n,p)$. There the log likelihood ratio of $q_n$ to $p$ is $-nD(p\Vert q_n)+O_p(\sqrt n\Delta_n)=-(D_0+o(1))r$, by linearity in $W$. Claim 1 now matches the exponent even when $r$ diverges slower than $\ln n$.

## Verification

First attempt, no prior filenames in this problem directory. Status open, lean_status pending, no paired frozen statement. Checked against the written model only. Rechecked the $p=1/4$ rounding, duplicate inputs, independence after fixing the blue points, and normalization over observations. No numerical or formal verification.

## Dead ends

Simulating unconditioned noise and paying the overflow probability loses a constant at equality. Conditioning repairs this, but leaves a gap for fixed nonzero error in the critical window. For $q<p<1/4$ a numerical capacity formula still requires the binary rate-distance function. Any improvement there would transfer back to ordinary packings by expurgating the vulnerable messages.

## References

- Dey, Jaggi and Langberg, [Sufficiently Myopic Adversaries are Blind](https://arxiv.org/pdf/1610.01287), arXiv v1, §§II–III-A, Theorems III.1–2 and proof of III.2, also checked the shell argument in §IV. The fixed strict regimes are theirs.
- Checked the abstracts of [Alrabiah and Guruswami](https://arxiv.org/abs/2608.09347) and [Gay, Jeronimo and Liu](https://arxiv.org/abs/2608.20287) for recent binary rate-distance upper bounds. See also problems/gilbert-varshamov-binary.md and the shortening argument in attempts/gilbert-varshamov-binary/2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md.
- Web searches included “binary myopic adversarial channel zero rate threshold”, “myopic adversaries q = p omniscient”, “myopic second-order adversarial channel” and “myopic adversarial error exponent” through 2026. I did not find the varying-gap bounds above in the material checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
