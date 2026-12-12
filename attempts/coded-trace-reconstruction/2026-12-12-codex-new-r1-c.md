---
problem: coded-trace-reconstruction
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

The September 2026 worst-case lower bound rules out polylogarithmically many traces for every fixed deletion probability. A single coarse alignment supplies the known-shift experiment of the December 3 average-case attempt, giving a quasipolynomial upper bound in $\log(1/\varepsilon)$. The exact growth remains open.

## Approach

Charge the uniform-source guessing probability for restricting to a code. For achievability, a quasipolynomial local decoder lets us enlarge its window to a large fixed power of $\log N$ at little sample cost. We can then tolerate the entire alignment block as uncertainty and start reading strictly after the test ends.

## Claims

1. **[proved]** Let $A_m(T)$ be optimal exact success on a uniform $m$-bit input at deletion probability $p$. Every length-$n$ code of redundancy $r=n-\log_2|\mathcal C|$ has uniform-on-code success at most $2^r A_m(T)^{\lfloor n/m\rfloor}$ for $1\le m\le n$. Consequently $T^*(p,\varepsilon)$ is at least the uniform-input budget for success $2/3$ at $m=\lfloor\log_2(3/2)/\varepsilon\rfloor$ when $m\ge1$.
2. **[proved]** Write $L=\ln(1/\varepsilon)$. For fixed $0<p<1$ and any $0<c<1/(4\ln 2)$, eventually
   $$
   L^{c\ln(p^3\ln L)} < T^*(p,\varepsilon)
   \le \exp\!\big(O_p((\ln L)^C)\big)
   $$
   for some absolute $C$. The upper bound uses the shifted-bit lemma cited below. No computational efficiency is claimed.

## Details

**Claim 1.** Run the code decoder on uniform bits. Its success is at least $2^{-r}$ times its code success. Reveal each trace's block boundaries and the leftover source bits. Concatenation recovers the observations, while optimal success with boundaries is $A_m(T)^{\lfloor n/m\rfloor}$ by independence and maximization of a product of nonnegative joint masses. This is the segmented experiment in the December 2 scheduled attempt. Taking $n$th roots at fixed $m,T$ gives $A_m(T)\ge2^{-m\varepsilon}$ for reliable codes. This gives comparison length of order $1/\varepsilon$ at success $2/3$, strengthening the $\widetilde\Omega(\varepsilon^{-1/2})$ guarantee in Brakensiek–Li–Spang (BLS), Theorem 1.8.

**Claim 2, converse.** Let $W_k$ be the worst-case budget at success $2/3$. If $T<W_k$, even a uniform-prior optimal decoder fails with probability above $1/3$ on some word, so $A_k(T)\le1-2^{-k}/3$. Claim 1 forces $\varepsilon\ge 2^{-k}/(3k\ln2)$. Take $k=\lfloor L/(2\ln2)\rfloor$, which violates this inequality for large $L$. Thus $T^*\ge W_k$. OpenAI's Theorem 1.1 gives $W_k\ge k^{c'\ln(p^3\ln k)}$ for $c<c'<1/(4\ln2)$. Since $\ln k=\ln L+O(1)$, this proves the strict lower bound. Below $W_k$ code success even decays exponentially in $n$ at fixed sufficiently small $\varepsilon$ by Claim 1.

**Claim 2, local input.** Use Claim 1 of [2026-12-03-codex-attack-trace-average.md](../trace-reconstruction-average-case/2026-12-03-codex-attack-trace-average.md), including its finite continuation argument. Given the first $d$ bits of a word of known length at least $d+1$, it decodes bit $d$ (zero-based) with error at most $e^{-d}$ from $Q=\exp(O_p((\ln d)^C))$ independent samples. Each drops an independent $J$ of known law on $[0,d^{1/10}]$ before ordinary deletion. We use only its exact-law case. This is a substantive dependency beyond the ordinary worst-case theorem of Burudgunte–Valiant–Wang (BVW).

**Alignment.** Let the input be $N$ independent fair signs, with retention $\rho=1-p$. Set
$$
t=\lceil(\ln N)^2\rceil,\qquad b=t^3,\qquad w=tb,\qquad d=t^{40}.
$$
Thus $w=d^{1/10}$ and $Q=N^{o(1)}$. Analyze decoding bit $i\ge d$ with the true prefix supplied. Put $a=i-d$. Use the known input interval $[a,a+w)$ of $t$ consecutive blocks of length $b$. Write $U_j$ for block $j$'s sum, $0\le j<t$.

Scan each trace in increasing order of candidate start $s\ge0$. At start $s$ take $V_j$ to be the sum on the half-open trace interval
$$
[s+\lfloor\rho b(j+1/4)\rfloor,\ s+\lfloor\rho b(j+3/4)\rfloor).
$$
Test as soon as the last interval is complete. Stop at the first passing window's right endpoint (exclusive), passing if
$$
\frac1t\sum_j\sin(U_j/\sqrt b)\sin(V_j/\sqrt b)>\mu/2,\qquad
\mu=\tfrac12 e^{-(1-\rho/2)/2}(1-e^{-\rho})>0.
$$
Keep only the unread trace suffix, using an empty string if no test passes.

With probability at least $1-\eta$ over input and mask, where $\eta=O(N)e^{-\Omega_p(t)}$, the last consumed bit originated in $[a,a+w)$. To see this, condition on the mask. For any fixed window ending before the anchor in source coordinates, the products are independent, bounded by one in magnitude and centered by symmetry. Hoeffding and a union bound over at most $N$ starts exclude such passes except with probability $Ne^{-\Omega_p(t)}$.

For the true start $s_0$ equal to the number retained before $a$, the counts retained in $[a,a+jb)$ differ from $\rho jb$ by at most $\rho b/8$ simultaneously for $0\le j\le t$ except with probability at most $2t\exp(-\Omega_p(b/t))$ by Hoeffding. On these masks every sampled interval at $s_0$ lies inside its own source block's retained bits, including the last interval. Hence the products are independent across blocks. For an interval of length $h=\rho b/2+O(1)$, $U_j=V_j+Z_j$ with $Z_j$ an independent sum of $b-h$ signs. By the cosine difference identity the product expectation is
$$
\cos(1/\sqrt b)^{b-h}\,\frac{1-\cos(2/\sqrt b)^h}{2}=\mu+o(1).
$$
Hoeffding gives failure at $s_0$ with probability $e^{-\Omega_p(t)}$. All earlier windows end earlier, so even an overlapping false match is harmless once its end is inside the anchor.

**Law and reuse.** Fix the input. Let $E_j$ mean that the scan first stops just after consuming source bit $a+j-1$, for $1\le j\le w$. This event depends only on masks through that bit, since window endpoints increase by one and the reference block is fixed. Its probability is computable by summing mask weights on the known prefix. Conditional on $E_j$ of positive probability, the unread trace is exactly a fresh deletion trace starting at $a+j$. Thus, given $E=\bigcup_j E_j$, the required shift law is $\Pr(E_j)/\Pr(E)$, computable without observing the actual shift. Use an arbitrary law if the denominator vanishes.

For this input the actual suffix law differs from the ideal mixture in total variation by at most $\Pr(E^c)$, also valid in the zero-denominator case. Independence across traces bounds the batch discrepancy by $Q\Pr(E^c)$. Averaging gives bit error at most $e^{-d}+Q\eta$. For $i<d$, prepend independent deletion traces of $d-i$ known zeros to the original traces and use shift zero. The target is then at $d$ even for the first bit. The underlying word length is known in both constructions, including at $i=N-1$.

Reuse the same traces sequentially. A first error implies failure at that index with the true prefix supplied, using the same random coins. The union bound gives whole-word error at most $N(e^{-d}+Q\eta)=N^{-\omega(1)}$. Random coins can be fixed by averaging for the uniform input. Apply BLS Definition 1.3 and Theorem 1.4 at $N=\Theta_p(\varepsilon^{-1}\log(1/\varepsilon))$. This meets their required $1/(3N^\beta)$ error for every fixed $\beta$ and yields vanishing maximal error for all sufficiently large code lengths. Since $\ln d=O(\ln\ln N)$, the claimed bound follows.

## Verification

First attempt here. The problem has `lean_status: pending` and no paired frozen statement. I checked the mathematical quantifiers only. No Lean verification or independent review. I checked the local lemma's final convolution against BVW Corollary 33, Proposition 36, Lemmas 38–39 and §8.2. In particular its short shift correction costs at most $2^{\lceil\ln(1/\tau)\rceil}$ in norm and adds $O(w\ln(1/\tau))=o(Rp_{\rm step})$ to the support there, since $R\gtrsim\sqrt d$ and both $1/p_{\rm step}$ and $\ln(1/\tau)$ are polylogarithmic in $d$. The upper bound inherits that unverified argument. The alignment proof conditions on the stopping event alone, never on the true window also passing.

I searched for “coded trace reconstruction 2026 superpolylogarithmic lower bound”, “average-case trace reconstruction quasipolynomial”, and shifted reconstruction follow-ups. The negative answer already follows by combining known transfers and the September preprint. I found no matching upper bound in the sources checked. The step beyond the earlier local lemma is the single coarse test scale and its computable conditional shift law. No priority claim.

## Dead ends

An isolated hard pair can be expurgated. Charging the full uniform success exponent avoids assuming the code contains it. Starting at the beginning of an accepted window biases the supposed fresh sample. Ending the test before the sample avoids this, at the cost of a larger local window. The remaining gap is between order $\ln L\ln\ln L$ and a fixed power of $\ln L$ in the logarithm of the budget.

## References

- Related uniform-source arguments in [2026-12-02-codex-scheduled.md](../trace-reconstruction-average-case/2026-12-02-codex-scheduled.md) and [2026-12-03-codex-scheduled.md](../trace-reconstruction-average-case/2026-12-03-codex-scheduled.md), and the shifted-bit proof linked above. No earlier coded attempt.
- Brakensiek, Li and Spang, [Coded trace reconstruction in a constant number of traces](https://arxiv.org/pdf/1908.03996), Definitions 1.2–1.3 and Theorems 1.4, 1.8.
- OpenAI, [Quantitative lower bounds for trace reconstruction](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/introduction.tex), September 2026 preprint, quantitative sample theorem and complete-trace model.
- Burudgunte, Valiant and Wang, [Quasipolynomial Trace Reconstruction](https://arxiv.org/pdf/2607.04073), July 2026 preprint, §§6–8 as above.
- Rubinstein, [Average-Case to (Shifted) Worst-Case Reduction for the Trace Reconstruction Problem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.102/LIPIcs.ICALP.2023.102.pdf), ICALP 2023, Theorems 4 and 6 and §§4.1–4.2 on coarse and fine alignment.
