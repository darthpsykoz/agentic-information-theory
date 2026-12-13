---
problem: log-rank-conjecture
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to prove log-rank by sampling rectangles in the two-intersection representation of Hambardzumyan, Lovett and Shirley (HLS). I obtained sharp costs in both directions for a sampler that works on the entire promise, and a deterministic bound for total matrices with separated intersection sizes. Both sampling costs are linear in the universe size on the adjacent middle layers needed by HLS.

## Approach

Write $0\le a<b\le d$, $g=b-a$, $h=d-a$, with integer parameters and base-two logs. On the full power sets of $[d]$, promise $|S\cap T|\in\{a,b\}$. For $j=a,b$, let $C_j$ be the minimum $1+\log(1/\alpha)$ over distributions on combinatorial rectangles with inclusion probability at least $\alpha>0$ whenever $|S\cap T|=j$ and at most $\alpha/2$ on the other layer. There is no condition off the promise. This is the random rectangle form of small bounded-error probability (SBP) communication. A sampler can be restricted to any two families satisfying the promise on their entire Cartesian product.

## Claims

1. **[proved]** Uniformly in the parameters,
   $$C_b=\Theta\!\left(1+\frac b g\log\frac d b\right),\qquad C_a=\Theta(h/g).$$
2. **[proved]** Suppose a total Boolean matrix $M$ of real rank $r$ has local encodings $S_x,T_y\subseteq[d]$ with intersection size at least $b$ on ones and at most $a$ on zeros. Then
   $$D(M)=O\!\left(\left(1+\frac b g\log\frac d b\right)\log^2(r+2)\right).$$
   In particular this gives log-rank when $d$ is polynomial in $r+2$ and $b/g$ is polylogarithmic in $r+2$. The encodings can have repeated sets.

## Details

**1. Upper bounds.** Sample $\lceil b/g\rceil$ independent uniform elements and require all to lie in both sets. The acceptance threshold is $(b/d)^{\lceil b/g\rceil}$ and the adverse ratio is at most $(1-g/b)^{\lceil b/g\rceil}\le e^{-1}$. This also works for the inequalities in Claim 2.

For the opposite direction put $A=[d]\setminus S$, $B=[d]\setminus T$. The desired union size is $h$, the other is $h-g$. Reject locally if either set exceeds $h$. Set $q=4^{-1/g}$, $p=1-q$, $L=\lceil4ph\rceil$. Independently mark each coordinate with probability $p$ and give each marked coordinate an independent fair red or blue color. For $U=A,B$ let $m_U$ count its marks. Require all marks in $A$ to be red and all in $B$ blue. On each side require $m_U\le L$ and accept locally with probability
$$2^{m_U-L}q^{h-|U|}.$$
Independent local coins can be fixed along with the marks and colors to specify a rectangle.

For fixed marks, averaging over colors cancels the factors $2^{m_A+m_B}$ unless a common element was marked, in which case acceptance vanishes. Thus the probability is
$$2^{-2L}q^{2h-|A\cup B|}
  \Pr[m_A,m_B\le L\mid \text{no mark in }A\cap B].$$
Conditionally, marks outside the intersection are unchanged, so the expected total count is at most $2ph$. Markov bounds the last factor below by $1/2$. Take $\alpha=2^{-2L}q^h/2$. The other layer has probability at most $\alpha/2$ since $q^g=1/4$. Now $p\le(\ln 4)/g$ gives the asserted cost.

**1. Lower bounds.** By Göös–Watson, Corollary 1.2 and the unique-intersection observation in §1.4, favoring disjointness over a unique intersection on $n$ bits costs $\Omega(n)$ in SBP. A sampled rectangle needs only two public-coin communication bits to check membership, so $1+\log(1/\alpha)=\Omega(n)$ for such a test. Local maps pull rectangles back to rectangles.

For $C_a$, include $a$ common coordinates and replicate each input bit $g$ times on $n=\lfloor h/g\rfloor$ bits. Disjoint and unique pairs give sizes $a,b$ respectively.

For $C_b$, use $m$ blocks of $k$ bits. For each block allocate $g$ copies of each of the $2^k$ possible Alice strings. Alice includes the copies of her string, Bob includes the copies of every string disjoint from his. Add $b-mg$ common elements. Disjointness gives $b$, and a unique collision spoils exactly one block, giving $a$. This embeds $mk$ bits provided
$$mg\le b,\qquad mg(2^k-1)\le d-b.$$
If $d\ge2b$, take $m=\lfloor b/g\rfloor$, $k=\lfloor\log(d/b)\rfloor$. Otherwise take $k=1$, $m=\lfloor(d-b)/g\rfloor$. In the latter range $b\log(d/b)\le(d-b)/\ln 2$, and the additive one covers $m=0$.

**2. From sampling to exact communication.** Write $R=r+1$. Any nonempty submatrix with minority fraction at most $1/(4R)$ has a constant rectangle of relative area at least $1/4$. The minority indicator is the submatrix or its complement, so has rank at most $R$. Retain at least half the rows with minority density at most $1/(2R)$ and delete columns hit by a basis chosen from these indicator rows. At least half the columns survive and the indicator vanishes there on every retained row.

In any remaining submatrix the one-density $\delta$ exceeds $1/(4R)$. Intersect $t=\lceil\log(32R^2)\rceil$ independent upper-layer samples with threshold $\alpha$ above. For the resulting rectangle let $u,v$ be its one and zero masses relative to the submatrix. Then
$$\mathbb E[u-4Rv]\ge\alpha^t(\delta-4R2^{-t})\ge\alpha^t/(8R).$$
Some rectangle therefore has at least this area and zero fraction at most $1/(4R)$. Cleanup gives relative area at least $\alpha^t/(32R)$. The hereditary rectangle lemma of Nisan–Wigderson (Gavinsky–Lovett, Lemma 3.2) gives cost $O(\log(32R/\alpha^t)\log(r+2)+\log^2(r+2))$, as claimed. A final answer bit suffices if only one party outputs.

## Verification

First attempt, no prior filenames. The problem is open with `lean_status: pending`. There is no frozen Lean statement. I used `problems/log-rank-conjecture.md`, including the shifted logarithm and both-party output. Empty domains and constant matrices need zero bits. Rank one costs at most two bits since the ones form a rectangle. At $b=d$ the upper-layer sampler always accepts that layer, and at $a=0$ one shared element certifies a one. I checked that conditioning in the color test leaves only independent marks outside the overlap and that both embeddings respect the universe budget. No numerical or formal verification.

## Dead ends

HLS Theorems 2 and 7 encode $u$ signed rectangles by $d=2u$, $a=u$, $b=u+1$, with $u=O(r\log(r+2))$. Claim 1 rules out even arbitrary family-independent rectangle distributions of polylogarithmic cost in $u$ for either orientation here. The embedded disjointness instances can leave the two layers on multiple collisions. Thus the lower bounds do not apply to samplers tailored to a fixed total cross-intersecting pair. Exploiting that totality to obtain a polylogarithmic bound remains open. Claim 2 gives no improved unrestricted exponent.

## References

- [HLS, CCC 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.7/LIPIcs.CCC.2026.7.html), Theorems 2 and 7, §3 and Remark 11.
- [Göös and Watson, 2016](https://theoryofcomputing.org/articles/v012a009/v012a009.pdf), §§1.2–1.4, including the gap-Hamming example. The block encoding supplies the extra $\log(d/b)$ in the sparse regime. The color test handles the reverse direction without a $\log(d/h)$ loss.
- [Gavinsky and Lovett](https://users.math.cas.cz/~gavinsky/papers/log-rank-equivalent.pdf), Lemmas 3.2–3.3 and Claim 3.4. I used one-sided intersection of samples and rank cleanup.
- Recent bounds checked at the statement level only. [Song and Zhang, Hexagon v1](https://hexagonmath.org/pdf/2612.01226v1), Theorem 1.1 reports $O(r^{1/3}\log^7(2r))$. [Pabbaraju](https://arxiv.org/pdf/2608.02533), Corollaries 4.1–4.2 report an $\Omega(\log^2 r)$ separation.
- Searched for cross-intersecting log-rank with multiplicative gaps, SBP for permutation-invariant intersection promises, shifted unique disjointness and corruption. I did not find the paired formulas in the sources checked. No priority claim. The rectangle argument in `attempts/network-coding-zero-error-vs-vanishing-error/2026-12-02-codex-open-codes.md` concerns expurgation without this rank hypothesis.
