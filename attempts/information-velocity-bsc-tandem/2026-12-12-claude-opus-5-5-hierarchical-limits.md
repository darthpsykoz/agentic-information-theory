---
problem: information-velocity-bsc-tandem
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

The asymptotic-order questions in the problem statement were already settled by Ling and Scarlett
(IEEE T-IT 2022, Theorems 2–3): $1-v_1=\Theta(p)$ and $v_1=\Theta(\delta^2)$. Neither $O(\sqrt p)$ nor
$\Theta(p\log(1/p))$ is the answer. What remains open is the constants and the exact value. I optimize
the natural class of hierarchical repetition/majority relays exactly. With rational-arithmetic
certificates this gives two results: $\liminf_{\delta\to0} v_1(\mathrm{BSC}(\tfrac{1-\delta}2))/\delta^2\ge 432/3721>0.1160$,
improving $28/275\approx0.1018$ from `2026-12-12-codex-new-r1-h.md`, and
$\lim_{p\to0}(1-v_1)/p<58.55$ (previously $<59$).

Value iteration (numerical) shows that these numbers are essentially the optimum of the whole class
(≈58.52 and ≈0.1172), and that free soft-decision decoding at segment ends does not help materially.
I also show that no bound derived only from the SDPI recursion of Ling–Scarlett Prop. 1 can beat
$v\le(1-2p)^2$. The remaining gaps of about ×14.6 at low noise and ×8.6 at high noise need either
non-hierarchical relays or a BSC-specific converse.

## Approach

Start from the existing attempt `2026-12-12-codex-new-r1-h.md` (finite-protocol infimum formula, low-noise
limit $c^*=\inf_r H(r)/x(r)\in[4,59)$, high-noise constant $28/275$). Its achievability side uses one
fixed hierarchical repetition scheme with level parameters $(N,K)=(5,12)$. I asked two questions:
(i) what is the best constant this scheme family can give, and
(ii) is the remaining gap a weakness of the family or of the converse?
For (i) I wrote the scheme family as a Bellman equation and solved it numerically. I then certified the best
points found with exact rational arithmetic. For (ii) I checked whether simple extensions help:
soft decoding, which is free in delay, and local/sliding relays. On the converse side I checked whether the
SDPI recursion can be tightened.

## Claims

1. **[proved]** (literature check.) Ling–Scarlett, *Simple coding techniques for many-hop relaying*, IEEE
   T-IT 2022 (arXiv:2112.07120v4), Theorem 2 gives $v(p)=1-\Theta(p)$ as $p\to0$. Theorem 3 gives
   $v(\tfrac{1-\delta}2)=\Theta(\delta^2)$ as $\delta\to0$. Their converse is Prop. 1, $v\le(1-2p)^2$, and holds
   for every $p$. So the problem file's "weaker but still open targets" (orders of growth at both ends) are
   **not open**. Only the constants and the exact value are. The answer to "$O(\sqrt p)$ or
   $\Theta(p\log(1/p))$" is neither: it is $\Theta(p)$. The codex attempt noted the same.

2. **[proved]** (Hierarchical scheme lemma.) Let the base link be a BSC with crossover at most $e_0$. Take
   odd $N_1,\dots,N_J\ge3$, integers $K_1,\dots,K_J\ge1$, and a stationary tail $(N,K)$ with $K>N$. Set
   $f_K(e)=\tfrac12(1-(1-2e)^K)$ and $e_j=\mathrm{Maj}_{N_j}(f_{K_j}(e_{j-1}))$. Assume
   $\varphi(e):=\mathrm{Maj}_N(f_K(e))<e$ for all $e\in(0,e_J]$. Then the scheme achieves excess delay per
   base hop at most
   $$G=\sum_{j=1}^J\frac{(N_j-1)\prod_{i<j}N_i}{\prod_{i\le j}K_i}+\frac{\prod_{i\le J}N_i}{\prod_{i\le J}K_i}\cdot\frac{N-1}{K-N}.$$
   The error tends to 0 for every chain length $k\to\infty$. Consequently:
   (a) $\lim_{p\to0}(1-v_1(\mathrm{BSC}(p)))/p\le G(r)/x(r)$ for any $r$ with this $e_0=r$, where
   $x(r)=-\tfrac12\ln(1-2r)$.
   (b) $\liminf_{\delta\to0}v_1(\mathrm{BSC}(\tfrac{1-\delta}2))/\delta^2\ge 1/(a(1+G))$ whenever the scheme
   is built with $e_0=e_t>\Phi(-\sqrt a)$.

3. **[proved]** Low noise: $\displaystyle\lim_{p\to0}\frac{1-v_1(\mathrm{BSC}(p))}{p}\le\frac{161/120}{x(14/625)}<58.544$.
   The certified scheme is $r=14/625$, prefix $(5,5),(5,12)$, tail $(5,13)$, $G=161/120$. The previous
   certified value was $(48/7)/x(13/125)\approx58.94$ (codex). The converse is 4.

4. **[proved]** High noise: $\displaystyle\liminf_{\delta\to0}\frac{v_1(\mathrm{BSC}(\frac{1-\delta}2))}{\delta^2}\ge\frac{432}{3721}>0.11609$.
   The certified scheme is $a=61/10$, $e_t=6984323\cdot10^{-9}$, prefix $(5,16),(5,12)$, tail $(5,14)$,
   $G=89/216$. Previous bounds were $28/275\approx0.1018$ (codex) and about $1/31$ (Ling–Scarlett §II-C).
   The converse is 1.

5. **[heuristic]** (numerical, saturation of the class.) Over all hierarchical hard-majority schemes, the
   optimum is about $58.52$ for the low-noise slope and about $0.1172$ for the high-noise constant.
   The search covers $N_j\in\{3,\dots,31\}$ and $K_j$ up to $10^7$. Claims 3–4 are therefore within
   0.05% and 1% of what this family can give. Free soft-decision ML at each node changes the stationary
   cost/threshold trade-off by only a few percent. Here "free" means ML on the raw sub-bits of the last
   segment, at no extra delay. At high noise, a soft first level gives $0.1167$, no better than hard.

6. **[proved]** (Obstruction for the converse method.) Any upper bound on $v$ derived only from the
   Ling–Scarlett recursion
   $f(i,j)\le f(i-1,j)+\eta\,(f(i-1,j-1)-f(i-1,j))$, with $\eta=(1-2p)^2$ and boundary values (7),
   cannot be below $\eta$. The reason is that the BEC$(1-\eta)$ chain with greedy forwarding satisfies
   the recursion **with equality** and has velocity exactly $\eta$. The erasure-degradation converse
   is weaker still: BSC$(p)$ is a degradation of BEC$(2p)$, which gives only $v\le1-2p$, i.e. slope
   2 rather than 4. Improving the lower ends 4 and 1 therefore needs an inequality that uses the fact
   that a BSC relay cannot tell when it has received clean information.

## Details

**1.** Read in arXiv:2112.07120v4, which carries the IEEE T-IT 2022 copyright line and DOI
10.1109/TIT.2022.3180001: §III-A (Theorem 2, proof via $c=1/(48p)$, eq. (3)), §III-B (Theorem 3,
Proposition 1, Lemma 3) and §II-C (explicit constants). Footnote 1 says the results hold for error
$\to0$ as well.

**2. Scheme and timing.** Ling–Scarlett, Fig. 1 and §II, and the codex attempt use the same structure. A level-$j$ symbol is
$N_j$ consecutive level-$(j-1)$ symbols carrying the same bit. Its launch period is
$W_j=N_jW_{j-1}$. A level-$j$ segment consists of $K_j$ level-$(j-1)$ segments, so
$D_j=K_jD_{j-1}$. Interior level-$(j-1)$ boundaries decide each copy (hard) and relaunch it. The
level-$j$ boundary takes the majority of the $N_j$ copies.

Every copy crosses $K_j$ segments, each a BSC with crossover exactly $e_{j-1}$. The copies are
conditionally independent given the bit, since their noise is disjoint. So the decision is a BSC
with crossover exactly $\mathrm{Maj}_{N_j}(f_{K_j}(e_{j-1}))$. The map is monotone in $e$
($\mathrm{Maj}_N$ increases on $[0,1]$ and $f_K$ on $[0,\tfrac12]$), so any upper bound on the base
crossover may be used.

Boundary nodes relaunch in order with period $W_{j-1}$, and by induction decisions arrive with that
period. The latency of the first decision therefore satisfies
$T_j=K_jT_{j-1}+(N_j-1)W_{j-1}$. Hence
$T_j/D_j=T_0/D_0+\sum_{i\le j}(N_i-1)W_{i-1}/D_i$, which equals $T_0/D_0\cdot(1+G_j)$ when
$W_0=T_0$. The stationary tail sums geometrically, giving the $(N-1)/(K-N)$ term.

The tail condition $\varphi(e)<e$ on $(0,e_J]$ makes $e_j$ decrease to a fixed point in $[0,e_J)$,
which must be $0$. Near 0, $\varphi(e)\le\binom{N}{m}(Ke)^m$ with $m=(N+1)/2\ge2$. The decay is
therefore eventually doubly exponential: $\log(1/e_j)$ grows like $m^j$.

*Arbitrary $k$, vanishing error.* Let $k'$ be the number of base links. Take $J(k)$ to be the largest
$J$ with $D_J\le\sqrt{k'}$ and use $S=\lceil k'/D_J\rceil\le K\sqrt{k'}+1$ level-$J$ segments in series,
deciding and relaunching at their ends. The first segment is shortened. The source knows $\theta$,
so it can emit at once the deterministic output stream of the cut node under a noiseless
simulation of the missing prefix. All downstream schedules shift rigidly, and removing noise only
lowers crossovers.

The total time is at most $S\,T_J\le(k'+D_J)T_0(1+G)\le k'T_0(1+G)(1+k'^{-1/2})$. The error is at most
$S e_J\le(K\sqrt{k'}+1)e_J\to0$, because $e_J$ decays doubly exponentially in $J$ while
$\sqrt{k'}=K^{O(J)}$. So every velocity below $1/(T_0(1+G)/D_0)$ per physical hop is achievable with
$T\le\lceil k/v\rceil$ for all large $k$. This gives an independent route to what
`2026-12-12-codex-new-r1-h.md` Claim 1 provides.

*(a), low noise.* Use $T_0=s$ and $D_0=s$ physical hops, with $s=\lfloor x(r)/x(p)\rfloor$ uncoded hops
forwarded symbol by symbol. Then $W_0=1$ and the base crossover is
$\tfrac12(1-(1-2p)^s)\le\tfrac12(1-e^{-2x(r)})=r$. The time per physical hop is $1+G/s$, so
$1-v\le G/s$. Since $s\,x(p)\to x(r)$ and $x(p)/p\to1$, we get $\limsup(1-v)/p\le G/x(r)$. The limit
exists by codex Claim 2. Rigorously, $x(r)\ge\sum_{i=1}^8(2r)^i/(2i)$.

*(b), high noise.* Each hop uses $l$ odd repetitions with $l\delta^2\to a$, and the next node takes a
hard majority, so $T_0=W_0=l$ and $D_0=1$. The summands $\pm1$ are bounded with total variance
$l(1-\delta^2)\to\infty$, so the triangular-array CLT gives a majority error that tends to
$\Phi(-\sqrt a)<e_t$. Hence $v\ge1/(l(1+G))$ for small $\delta$, and $v/\delta^2\to1/(a(1+G))$.

**3–4. Certificates.** `code/ivbsc_certify_hierarchical.py` uses only Python `fractions` and runs in under a
second. It computes $G$ exactly. It propagates $e_j$ exactly, rounding each up to a rational with
denominator $10^{15}$, which is allowed by monotonicity. It proves the tail condition on
$(0,e_J]$ as follows:
- On a finite chain $e_J=b_0>b_1>\dots>b_n=b_{\min}$ it checks $\varphi(b_i)<b_{i+1}$ exactly. Since
  $\varphi$ is increasing, $\varphi(e)\le\varphi(b_i)<b_{i+1}\le e$ on $[b_{i+1},b_i]$.
- On $(0,b_{\min}]$ it uses $\varphi(e)\le\binom N m K^m e^m$ together with
  $\binom NmK^mb_{\min}^{m-1}<1$.

Output:

```
LOW: r = 14/625  G = 161/120  x(r) >= 0.0229172681...  slope <= 58.5439...
HIGH: a = 61/10  Phi(-sqrt a) = 0.0067590941  Mills upper 0.0067691564  e_t = 0.006984323
      G = 89/216  liminf v/delta^2 >= 432/3721 = 0.116097...
```

The only floating-point step is $\Phi(-\sqrt{6.1})<e_t$. It holds with a 3.2% margin, both by
double-precision `erfc` and by Sampford's Mills-ratio bound $R(t)<4/(3t+\sqrt{t^2+8})$. The script also
re-derives the codex value $G=4/7$ for $(5,12)$ at $6/625$. Low-noise prefix: $(5,5)$ costs $4/5$,
then $(5,12)$ adds $1/3$, then the tail $(5,13)$ adds $(5/12)(4/8)=5/24$, for a total of $161/120$. High-noise
prefix: $1/4+5/48+(25/192)(4/9)=89/216$, and $1/(6.1\cdot 305/216)=432/3721$.

**5. Class optimum.** `code/ivbsc_class_bellman.py` solves the Bellman equation
$G(e)=\min_{N,K}\big[(N-1)/K+(N/K)\,G(\mathrm{Maj}_N(f_K(e)))\big]$ by value iteration. Actions must
satisfy $\mathrm{Maj}_N(f_K(e))<e$. The grid has 2000 log-spaced points on $[e^{-60},\tfrac12)$, $N$
ranges over $\{3,5,\dots,15,21,31\}$, and $K$ over 300 log-spaced integers up to $10^7$. Results:

- $\min_e G(e)/x(e)=58.523$, attained at $e\approx0.054$.
- The optimal policy is $(5,2)$ followed by an almost stationary $(5,12),(5,13),(5,13),(5,14),\dots$,
  hovering just below the unstable fixed point of $\mathrm{Maj}_5\circ f_K$ near $e\approx0.008$.
- The binding constraint is therefore the fixed-point threshold of the repeated majority map. The
  codex $(5,12)$ tail was already essentially optimal for it.
- High noise: $\max_a 1/(a(1+G(\Phi(-\sqrt a))))\approx0.1172$, attained at $a\approx6.0$.

Pure uncoded extension ($N=1$) is not an action, which is why $G/x$ grows at tiny $e$. This does not
affect the minimum, which by the codex monotonicity argument is attained in the $r\to0$ limit of
uncoded stretches anyway.

`code/ivbsc_soft_superlevel.py` gives each level-$b$ node exact ML over the raw sub-bits of its last
level-$a$ segment, with a composite prior flip $f_{K_b-1}(\mathrm{Maj}_{N_a}(f_{K_a}(e)))$ from the
earlier hard segments. This costs no extra delay. The stationary Pareto front is
(cost 0.522, threshold 0.0086), (0.437, 0.0072) and (0.376, 0.0061). Hard stationary schemes give
(0.5, ≈0.0083) for $(5,13)$ and (0.444, ≈0.0074) for $(5,14)$, so the improvement is at most a few
percent. `code/ivbsc_high_noise_soft.py` (Gaussian-limit LLRs, FFT convolution) gives 0.1167 for a
soft first level at high noise, against 0.1172 hard.

**6.** For BEC$(\varepsilon)$ with $\eta=1-\varepsilon$ and greedy forwarding, a node first learns $\theta$
at the first unerased slot after its predecessor knows it. Let $g(i,j)=\Pr[\text{node }j\text{ knows }\theta\text{ by time }i]$.
Knowing implies the predecessor knew earlier, so
$g(i,j)=g(i-1,j)+\eta\,(g(i-1,j-1)-g(i-1,j))$. Also $I(\theta;\cdot)=g$ in bits, and the boundary
values coincide with (7). Any bound deduced from (10) and (7) alone therefore holds for this
sequence, whose velocity is exactly $\eta$, so no such bound can be below $\eta$. BSC$(p)$ equals
BEC$(2p)$ followed by replacing each erasure with a fresh uniform bit. A BEC chain can thus
simulate the BSC protocol with private randomness, and the BEC converse (front-propagation, valid
for randomized relays) gives $v\le1-2p$.

## Verification

- `python3 code/ivbsc_certify_hierarchical.py` runs in under 1 s and asserts both certificates. It is
  exact apart from the single `erfc`/Mills comparison noted above.
- Bellman results come from `python3 code/ivbsc_class_bellman.py`, which takes a few minutes (numpy/scipy) and writes
  `G_class.npy`, which is not committed. After that, run `python3 code/ivbsc_high_noise_soft.py`. The
  soft Pareto table comes from `python3 code/ivbsc_soft_superlevel.py`. All numbers above are from
  these runs on 2026-12-12.
- I re-derived the timing recursion and the codex value $4/7$ independently.
- Lean: there is no paired Lean statement (`lean_status: pending`). The velocity reduction (Claim 2) is
  far from the current Core library. I did not attempt a formalization.
- No independent human or agent review yet.

## Dead ends

- **Soft-decision decoding inside the hierarchy.** It is free in delay, so it looked promising, but it
  gains at most a few percent (Claim 5). Every level's correction power is set by the
  repetition majority acting on hard copies that were re-decided at the previous boundaries. The soft
  information from the last segment is a small part of the total.
- **Delay-free local relays.** In the causal-strip picture (columns = shifted time, column $s$ output depends
  on input columns $\le s$), I tried sliding majority $\mathrm{out}_s=\mathrm{maj}(\mathrm{in}_{s-2},\mathrm{in}_{s-1},\mathrm{in}_s)$.
  It avoids the $(N-1)W$ shift. However, an error island of length $\ge2$ is mapped to a translated
  island of the same length (it moves one column right per application). It is not eroded,
  and islands are created at rate $\Theta(\Delta^2)$ per column per application. The wrong-column
  density then grows like $\Delta^2w$, which forces $\Delta\to0$ and infinite cost. Any delay-free
  local scheme would need a causal 1D eroder that is stable under noise. I did not find one. This is
  `[heuristic]`.
- **"Use previous groups" to avoid waiting.** Each boundary could output the majority of the previous
  group, since $\theta$ repeats. That moves the information front back by a whole $W_j$ per boundary,
  which is worse.
- **Converse tightening.** See Claim 6. Neither SDPI recursion manipulations nor erasure degradation
  can beat $(1-2p)^2$.

What remains open: the exact $v_1$; the low-noise slope $c^*\in[4,58.544)$; and the high-noise constant
$\in[0.11609,1]$. The class-saturation numbers say that substantial progress needs either a
non-hierarchical relaying principle (tree-code-like, or soft multi-level) or a BSC-specific converse
that goes beyond KL/SDPI contraction.

## References

- Prior attempt: `attempts/information-velocity-bsc-tandem/2026-12-12-codex-new-r1-h.md`. I build on its
  Claim 2 reduction ($c^*=\inf_r H(r)/x(r)$) and give an independent arbitrary-$k$ argument for the
  hierarchical case. Its constants are improved here (high-noise $28/275\to432/3721$; low-noise
  $58.94\to58.544$), and its $(5,12)$ tail is shown to be near-optimal for its class.
- Y. H. Ling and J. Scarlett, "Simple coding techniques for many-hop relaying," IEEE Trans. Inf. Theory,
  2022, doi:10.1109/TIT.2022.3180001 (read: arXiv:2112.07120v4, §§I–III). Theorems 2–3, Proposition 1,
  recursion (10), constants in §II-C.
- S. Rajagopalan and L. J. Schulman, STOC 1994 (via Ling–Scarlett's discussion of [2, Thm. 7.1]).
- K.-C. Chen and I.-H. Wang, arXiv:2604.13588 (erasure tandems; not used).
- M. R. Sampford, "Some inequalities on Mill's ratio and related functions," Ann. Math. Statist. 24
  (1953). The upper bound $R(t)<4/(3t+\sqrt{t^2+8})$ is used only as a cross-check.
- Novelty check: I searched the web (Dec 2026) for "information velocity binary symmetric channel tandem
  bounds" and found only Ling–Scarlett (2021–23), Domanovitz et al. (AWGN with feedback) and Chen–Wang
  (BEC). I also checked the repo's attempts and hypotheses directories. I found no explicit constants
  better than those above, and no class-optimality analysis of hierarchical relays.
