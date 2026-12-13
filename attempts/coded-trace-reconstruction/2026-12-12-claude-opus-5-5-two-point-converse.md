---
problem: coded-trace-reconstruction
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove a non-asymptotic two-point strong converse. Every rate-$(1-\varepsilon)$ binary code that is
$T$-trace reconstructible satisfies
$$T\ \ge\ \max_{k\ge1}\ \frac{\ln\!\big(1/(2\ln2\cdot k2^k\varepsilon)\big)}{2\ln(1/\rho_k(p))},$$
where $\rho_k(p)$ is the largest single-trace Bhattacharyya coefficient between two distinct
length-$k$ inputs. If the bound fails, the decoding success tends to $0$ exponentially in $n$.

- At $k=1$ the TV form gives the simultaneous-erasure floor with an explicit constant.
- Chase's published Hellinger estimate turns the same bound into
  $\Omega_p(\log^{5/2}(1/\varepsilon)/(\log\log(1/\varepsilon))^7)$. This reproves the BLS lower bound
  by a worst-case route that does not use average-case results.
- The finite core is formalized in Lean. I computed $\rho_k$ exactly for $k\le12$.

On the upper side I make two observations from the refereed literature:

- BLS Theorem 1.4 combined with Rubinstein (ICALP 2023) gives
  $\exp(\tilde O_p(\log^{1/5}(1/\varepsilon)))$, a sketch that needs a polynomially small failure rate.
- The repetition remark that BLS use to get polynomially small failure does not prove it.

The central question is not resolved unconditionally. The negative answer in
`2026-12-12-codex-new-r1-c.md` still depends on an unrefereed September 2026 preprint.

## Approach

I first checked whether the stated dichotomy ($T^*=\mathrm{poly}\log(1/\varepsilon)$?) can be settled
from refereed sources alone. It cannot. Every refereed worst-case lower bound for trace reconstruction
is polynomial, and the superpolylogarithmic lower bound in `2026-12-12-codex-new-r1-c.md` (Claim 2)
needs the unrefereed $n^{\Omega(\log\log n)}$ worst-case bound.

I then took the uniform-source transfer of that attempt (its Claim 1), which I verified independently,
and made it quantitative in Hellinger form. The aim was a single computable converse that holds at
every $\varepsilon$ and recovers both known lower bounds: the $\log_{1/p}(1/\varepsilon)$ floor and the
$\tilde\Omega(\log^{5/2})$ bound.

## Claims

Notation: $p$ is the deletion probability; $P_x$ is the trace law of $x\in\{0,1\}^k$;
$\mathrm{BC}(P,Q)=\sum_w\sqrt{P(w)Q(w)}$; $\rho_k(p)=\max_{x\ne y\in\{0,1\}^k}\mathrm{BC}(P_x,P_y)$.
$W_k$ is the worst-case trace complexity at length $k$ with success $2/3$.

1. **[proved]** *(Two-point strong converse.)* Let $\mathcal C\subseteq\{0,1\}^n$ have
   $|\mathcal C|\ge 2^{(1-\varepsilon)n}$, and let some decoder from $T$ traces have average success
   $s_n$ over a uniform codeword. Then for every $k\le n$ and every $x\ne y\in\{0,1\}^k$,
   $$s_n\le 2^{\varepsilon n}\Big(1-2^{-k}\big(1-\mathrm{TV}(P_x^{\otimes T},P_y^{\otimes T})\big)\Big)^{\lfloor n/k\rfloor}.$$
   Hence, if $s_n\not\to0$ along a sequence $n\to\infty$ (in particular if $\mathcal C$ is $T$-trace
   reconstructible), then
   $1-\mathrm{TV}(P_x^{\otimes T},P_y^{\otimes T})\le k2^k\varepsilon\ln2$ for all $k$ and all
   $x\ne y\in\{0,1\}^k$. Otherwise $s_n\to0$ exponentially fast.
2. **[proved]** *(Hellinger form.)*
   $T^*(p,\varepsilon)\ge\max_{k\ge1}\ln\!\big(1/(2\ln2\cdot k2^k\varepsilon)\big)\big/\big(2\ln(1/\rho_k(p))\big)$.
   At $k=1$ the exact form is $T^*(p,\varepsilon)\ge\log_{1/p}\!\big(1/(2\varepsilon\ln2)\big)$.
3. **[proved]** *(Worst-case transfer.)* If $3k2^k\varepsilon\ln2<1$ then $T^*(p,\varepsilon)\ge W_k(p)$.
   This is the converse in `2026-12-12-codex-new-r1-c.md` Claim 2, here with an explicit admissible
   range of $k$. Consequently, if $T^*(p,\varepsilon)=\mathrm{poly}(\log(1/\varepsilon))$ then
   $W_k(p)=\mathrm{poly}(k)$.
4. **[proved]** (Using Chase's published Hellinger estimate as a cited input.) For fixed $p\in(0,1)$,
   $T^*(p,\varepsilon)\ge c_p\log^{5/2}(1/\varepsilon)/(\log\log(1/\varepsilon))^7$.
   This has the same order as BLS Corollary 1.9 and is proved by a different route.
5. **[proved]** The finite core of Claim 1 is checked in Lean 4: the decoder ≤ MAP bound, MAP
   garbling, MAP of independent blocks as a power, and the two-point MAP bound
   (`lean/InfoTheory/PaperProofs/CodedTraceTwoPoint.lean`).
6. **[sketch]** Exact values of $\rho_k(p)$ for $k\le12$ and
   $p\in\{0.1,0.3,0.5,0.7,0.9\}$, with the maximizing pairs and the resulting explicit lower bounds
   on $T^*$. Computed in double precision and not interval-certified; this is a sketch only because rigorous rounding (routine) was not done. The maximizing pairs change type with $p$:
   - For $p\le0.5$, the maximizers are single-symbol shifts $0^a10^b\leftrightarrow0^{a+1}10^{b-1}$ (or the
     complements), as in the Batu–Kannan–Khanna–McGregor pair.
   - For $p\ge0.7$, alternating-pattern pairs in the style of Chase take over.
7. **[sketch]** *(Upper bound from refereed sources.)*
   $T^*(p,\varepsilon)\le\exp\!\big(O_p(\log^{1/5}(1/\varepsilon)(\log\log(1/\varepsilon))^7)\big)$.
   This holds provided Rubinstein's average-case algorithm meets the polynomially small failure rate
   $\tfrac13N^{-6\beta}$ ($\beta\ge150$) that BLS Theorem 1.4 needs. The problem file's
   $\exp(O(\log^{1/3}(1/\varepsilon)))$ is therefore not the best bound available in refereed sources.
8. **[proved]** The justification BLS give for $T^{(avg)}_{q,\beta}(m)\le O(\beta\log m)\,T^{(avg)}_q(m)$
   (repeat the algorithm and take a majority vote) is invalid as an argument. Repetition cannot repair
   failures that are deterministic in the string. This affects every instantiation of BLS Theorem 1.4
   from an average-case algorithm that only guarantees success $1-o(1)$, including Claim 7 and, on its
   face, BLS Corollary 1.5. The inequality itself is not refuted.
9. **[sketch]** *(Conditional near-equivalence.)* Suppose Rubinstein's shifted worst-case problem
   (adversarial false samples, bounded shift, failure $<e^{-n}$) is solvable with $\mathrm{poly}(n)$
   samples. Then $T^*(p,\varepsilon)=\mathrm{poly}(\log(1/\varepsilon))$. Together with Claim 3, the
   central question is sandwiched between worst-case trace reconstruction at length
   $\approx\log_2(1/\varepsilon)$ and its shifted variant at length $O(\log(1/\varepsilon))$.

## Details

**Claim 1.**

1. *Code to uniform.* Run the code's decoder $D$ on a uniform $X\in\{0,1\}^n$. Its success is at least
   $\Pr[X\in\mathcal C]\cdot s_n=2^{-r}s_n$, with $r=n-\log_2|\mathcal C|\le\varepsilon n$.
   - The Lean lemma `code_success_le_map` gives
     $\sum_{c\in\mathcal C}\Pr[D=c\mid c]\le\mathrm{mapMass}$, where
     $\mathrm{mapMass}=\sum_y\max_xW(y|x)$.
   - So $|\mathcal C|s_n\le\mathrm{mapMass}(W_n)$, with $W_n$ the $T$-trace channel on $\{0,1\}^n$.
   - Randomized decoders are mixtures of deterministic ones and obey the same bound.
2. *Reveal block boundaries.* Split $[n]$ into $m=\lfloor n/k\rfloor$ blocks of length $k$ plus a
   remainder of length $n-km$. Let the observation be the $T$-tuple of per-block traces. The original
   traces are the concatenations, a deterministic function $g$ of this richer observation.
   - `map_mass_garble` gives $\mathrm{mapMass}(W_n)\le\mathrm{mapMass}(\text{revealed})$.
   - The revealed channel is a product of $m$ copies of $W_k^{\otimes T}$ and one remainder channel.
     By `map_mass_pi` (and the same product argument for the remainder, whose MAP mass is at most
     $2^{n-km}$), $\mathrm{mapMass}\le\mathrm{mapMass}(W_k^{\otimes T})^m2^{n-km}$.
3. *Two points.* Fix $x_0\ne y_0$ of length $k$. `map_mass_two_point` gives
   $\mathrm{mapMass}(W_k^{\otimes T})\le 2^k-2+\sum_w\max(P^{\otimes T}_{x_0},P^{\otimes T}_{y_0})(w)
   =2^k-1+\mathrm{TV}$, using $\sum\max(P,Q)=1+\mathrm{TV}(P,Q)$.
   - Combining the three steps: $s_n\le 2^{n}|\mathcal C|^{-1}\big(1-2^{-k}(1-\mathrm{TV})\big)^m$,
     which is the displayed bound.
4. *Taking logarithms.* With $\ln(1-u)\le-u$ and $m\ge n/k-1$, we get
   $\ln s_n\le n\big(\varepsilon\ln2-2^{-k}(1-\mathrm{TV})/k\big)+1$. This tends to $-\infty$ linearly in
   $n$ unless $1-\mathrm{TV}\le k2^k\varepsilon\ln2$.

**Claim 2.**

- For products, $\mathrm{BC}(P^{\otimes T},Q^{\otimes T})=\mathrm{BC}(P,Q)^T$.
- Le Cam's inequality $\mathrm{TV}\le\sqrt{1-\mathrm{BC}^2}$ (e.g. Tsybakov, *Introduction to
  Nonparametric Estimation*, Lemma 2.3, with $H^2=2(1-\mathrm{BC})$) and $1-\sqrt{1-u}\ge u/2$ give
  $1-\mathrm{TV}(P^{\otimes T},Q^{\otimes T})\ge\tfrac12\mathrm{BC}(P,Q)^{2T}$.
- Insert this into Claim 1 with the maximizing pair and solve for $T$.
- At $k=1$, $\mathrm{TV}(P_0^{\otimes T},P_1^{\otimes T})=1-p^T$ exactly, because the only shared
  outcome is "all $T$ traces empty". Claim 1 then reads $p^T\le2\varepsilon\ln2$.

**Claim 3.**

- If $T<W_k$, then for the uniform-prior MAP decoder some word fails with probability above $1/3$. So
  $\mathrm{mapMass}(W_k^{\otimes T})2^{-k}\le1-2^{-k}/3$.
- Steps 1–4 above with this bound in place of the two-point bound give $s_n\to0$ whenever
  $2^{-k}/(3k)>\varepsilon\ln2$.
- I re-derived the codex converse this way and found no error in it.

**Claim 4.**

- Chase (arXiv:1905.03031v2; *Ann. Inst. H. Poincaré Probab. Statist.* 57 (2021)), Section 2, proves
  $\sum_w(\sqrt{\mu(w)}-\sqrt{\nu(w)})^2\lesssim\log^7k/k^{3/2}$ for the traces $\mu,\nu$ of
  $x=(01)^j1(01)^{j+1}$ and $y=(01)^{j+1}1(01)^j$, with $k=4j+3$. His Theorem 1 states the result for
  every $q\in(0,1)$; the text carries out $q=1/2$ and states that the proof is analogous for general
  $q$.
- So $1-\rho_k\le C_p\log^7k/k^{3/2}$, and $\ln(1/\rho_k)\le2(1-\rho_k)$ once $\rho_k\ge1/2$.
- Take $k\equiv3\pmod4$ with $k\approx\tfrac12\log_2(1/\varepsilon)$. The numerator in Claim 2 is then
  at least $c\log(1/\varepsilon)$, which gives the stated bound.
- The structure behind it is $T^*\gtrsim(\ln(1/\varepsilon)-k\ln2)/H^2_{\min}(k)$: any single-trace
  Hellinger bound $k^{-a}$ for a worst-case pair at length $k$ gives $T^*\gtrsim\log^{1+a}(1/\varepsilon)$.
  This explains the numerology $5/2=1+3/2$. The same holds for Holden–Lyons, $9/4=1+5/4$, which also
  matches the average-case exponents.

**Claim 6 (numerics).** The script
[`two_point_bound.py`](two_point_bound.py) is self-contained and needs only numpy.

- It builds the exact embedding-count matrix $N(w,x)$ for all $x\in\{0,1\}^k$ and all words $w$ of
  length at most $k$. Then $P_x(w)=(1-p)^{|w|}p^{k-|w|}N(w,x)$.
- It computes the full Gram matrix of $\sqrt{P_x}$.
- `python3 two_point_bound.py --check` compares $\rho_k$ against brute-force enumeration of deletion
  masks for $k\le6$, $p\in\{0.3,0.5,0.9\}$. They agree to $10^{-12}$.
- `python3 two_point_bound.py 12` runs in seconds. Selected output:

| $k$ | $1-\rho_k(0.5)$ | maximizing pair at $p=0.5$ | $1-\rho_k(0.9)$ | maximizing pair at $p=0.9$ |
|---|---|---|---|---|
| 2 | 2.500e-01 | 01, 10 | 1.000e-02 | 01, 10 |
| 4 | 1.357e-01 | 1011, 1101 | 2.390e-03 | 0010, 0100 |
| 6 | 8.049e-02 | 000100, 001000 | 7.469e-04 | 010110, 011010 |
| 8 | 5.221e-02 | 00001000, 00010000 | 2.473e-04 | 01011001, 01100101 |
| 10 | 3.680e-02 | 0000010000, 0000100000 | 1.072e-04 | 0100110101, 0101001101 |
| 12 | 2.785e-02 | 111110111111, 111111011111 | 5.054e-05 | 011001101001, 011010011001 |

Resulting lower bounds, $\max_{k\le12}$ in Claim 2 against the $k=1$ floor:

| $p$ | $\varepsilon=10^{-6}$ | $10^{-9}$ | $10^{-12}$ | $10^{-15}$ |
|---|---|---|---|---|
| 0.3 | 14 (floor 12) | 39 (17) | 67 (23) | 95 (29) |
| 0.5 | 57 (20) | 170 (30) | 293 (40) | 415 (50) |
| 0.7 | 397 (38) | 1376 (58) | 2367 (77) | 3358 (96) |
| 0.9 | 26577 (129) | 94919 (194) | 163261 (260) | 231603 (325) |

For $\varepsilon\le10^{-9}$ the argmax is $k=12$, the cutoff. These are therefore not the full values of the
bound in Claim 2. The computation establishes concrete finite-$\varepsilon$ lower bounds, up to
floating-point rounding of order $10^{-12}$ in $\rho_k$. It says nothing about the asymptotic
exponent.

**Claim 7.**

- BLS Theorem 1.4 (arXiv v3) gives a rate-$(1-\varepsilon)$ code that is
  $(T^{(avg)}_{q,\beta}(n_R),q,\delta)$-reconstructible, with $n_R=\Theta_q(\varepsilon^{-1}\log\varepsilon^{-1})$
  and $\beta=\Theta_q(1)$.
- Its proof goes through Lemma 2.7, which needs $T^{(avg)}_{q,6\beta}$ with $\beta\ge150$. The
  $m$-protected strings it intersects with have density only $2^{-2m-3}=\Theta(n^{-2\beta})$, so a
  polynomially small average failure is genuinely needed.
- Rubinstein (ICALP 2023; arXiv:2207.11489) Theorem 1.1 gives $\exp(M\log^{1/5}n\log^7\log n)$ traces
  with success $1-o(1)$. His proof of Theorem 1.2 actually yields failure $O(1/n)$: per-bit failure
  $n^{-2}$, and well-behaved strings with probability $1-n^{-2}$ (Lemmas 3.6, 3.7, 3.9).
- Each of these exponents comes from a "sufficiently large constant $C$" in window lengths
  $\Theta(C\log n)$. That they can be pushed to $n^{-900}$ by enlarging $C$ is the unchecked step, so
  this claim is a sketch.

**Claim 8.** Here is a counterexample to the repetition argument.

- Let $A$ be an optimal average-case algorithm with success $1-o(1)$. Define $A'$ to output the
  complement of $A$'s answer whenever that answer starts with $00$.
- $A'$ has success at least $3/4-o(1)$. On strings starting with $00$, a quarter of all strings,
  every repetition of $A'$ fails whenever $A$ succeeds, so majority voting converges to the wrong
  answer.
- Hence "repeat and take a majority" does not lift success $2/3$, averaged over strings, to
  $1-m^{-\beta}$. A valid lift needs per-string success above $1/2$ on all but $m^{-\beta}$ of the
  strings, which an average guarantee does not give.

**Claim 9.**

- Rubinstein Theorem 1.2 with $h(n)=A\log n$ gives average-case sample complexity
  $\exp(C_2A\log(C_2\log N))=\mathrm{poly}(\log N)$.
- BLS Theorem 1.4 with $N=n_R$ then gives $\mathrm{poly}(\log(1/\varepsilon))$.
- This inherits the failure-rate gap of Claim 7. It also needs a polynomial shifted algorithm that
  tolerates false samples; Rubinstein's Remark 2 shows only that the shifted problem is at least as
  hard as the plain worst-case problem.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/CodedTraceTwoPoint.lean` contains `code_success_le_map`,
  `map_mass_garble`, `sup_pi_prod`, `map_mass_pi` and `map_mass_two_point`, over an arbitrary finite
  channel with weights in $\mathbb R_{\ge0}$. It ends with a `run_cmd` guard against non-standard
  axioms. `lake build InfoTheory.PaperProofs.CodedTraceTwoPoint` succeeds; the only warnings concern
  module-system imports. `lake env leanchecker InfoTheory.PaperProofs.CodedTraceTwoPoint` exits 0.
- **Not formalized:**
  - the identification of the deletion channel's block structure with the product channel;
  - Le Cam's inequality;
  - the final real-analysis step;
  - Chase's estimate.
- **Numerics.** The embedding-count computation was cross-checked against brute-force mask
  enumeration; see Claim 6.
- **Literature read for this attempt:**
  - BLS arXiv:1908.03996v3, the post-FOCS-2020 version: Definitions 1.2–1.3, Theorems 1.4 and 1.8,
    Corollaries 1.5 and 1.9, Remark 1.11, Lemmas 2.5 and 2.7, Appendix A.1.
  - Rubinstein arXiv:2207.11489 (ICALP 2023): Theorems 1.1–1.3, Definition 1, Section 3.
  - Chase arXiv:1905.03031v2: Theorem 1 and Section 2.
  - The introduction of the OpenAI September 2026 preprint. Its Theorem 1 states
    $T_{q,s}(n)\ge n^{c\log(q^3\log n)}$ with $q$ the deletion probability; this is unrefereed.
  - The BVW abstract (arXiv:2607.04073): a quasipolynomial worst-case bound; unrefereed.
- **No independent review.**

**Novelty check.**

- Searches run: "coded trace reconstruction high rate binary number of traces 2025/2026" (no post-2020
  coded results found), plus the sources above.
- The two-point Hellinger converse and its use with Chase's worst-case pair are not in BLS, whose lower
  bound goes through average-case reconstruction and their Theorem 1.8. They are not in the codex
  attempt either, which uses the $2/3$-worst-case budget.
- The worst-case transfer (Claim 3) is likely also derivable from BLS Theorem 1.8 combined with
  McGregor–Price–Vorotnikova (ESA 2014), Lemma 10. That lemma is paraphrased in Rubinstein §1.2 as
  "worst-case $f(n)$ required implies average-case $f(\log n)$ required". I did not check its
  success-probability conventions, so this is **[heuristic]**.
- I claim no asymptotic improvement of the lower bound. The new content is the explicit two-point
  strong converse, its formal core, and the exact small-$k$ data.
- Claims 7–8 are observations about existing papers, not new theorems.

## Dead ends

- **Multi-pair amplification.**
  - Idea: pair the strings of length $K=k_0B$ by swapping a Chase-type hard pair $(a,b)$ in the first
    aligned block that equals $a$ or $b$. This is an involution, and by data processing every pair
    has $\mathrm{BC}\ge\mathrm{BC}(P_a,P_b)$. With $B\approx2^{k_0}$ the matching covers a constant
    fraction of $\{0,1\}^K$, so the factor $2^{-k}$ in Claim 1 disappears.
  - Obstruction: the block length $K=k_02^{k_0}$ enters the denominator instead. The condition becomes
    $\rho^{2T}\lesssim K\varepsilon$, so $k_0\le\log_2(1/\varepsilon)-\log_2\log_2(1/\varepsilon)$ again.
    The density of a hard local pattern is intrinsic, so this gains at most a constant factor over
    Claim 2.
- **Higher-confidence average-case bounds.** Use Chase's Theorem 2 (success at most $e^{-m^{0.15}}$
  below $c\log^{5/2}m/(\log\log m)^7$ traces) with codex Claim 1 ($A_m\ge2^{-m\varepsilon}$). This
  forces $m\gtrsim\varepsilon^{-1/0.85}$, which improves BLS's $m_1\approx\varepsilon^{-1/2}$ only by a
  constant in the exponent. It gives the same $\log^{5/2}$ order.
- **Black-box fix of the BLS failure requirement.**
  - Idea: separate the $0^m/1^m$ protection from the average-case block, so that an average-case
    algorithm with failure $o(1)$ suffices.
  - Obstruction: the trace of $0^mu1^m$ cannot be split exactly into a trace of $u$. Stripping leading
    0s and trailing 1s loses information about $u$'s own boundary runs, so the black box cannot be
    simulated.
  - Restricting the code to $\{x:\delta_x\le1/4\}$ and repeating works only if this set meets the
    protected strings. Those have density $\Theta(n^{-2\beta})$, which again needs polynomially small
    failure.
- **Unconditional disproof of $\mathrm{poly}\log$.** By Claim 3 an unconditional disproof needs a
  superpolynomial worst-case lower bound at length $\Theta(\log(1/\varepsilon))$. No refereed one
  exists, so I could not get one. The best refereed per-trace Hellinger bound is Chase's
  $\tilde O(k^{-3/2})$.

## What remains open

- **Unconditionally (refereed sources):** $\tilde\Omega(\log^{5/2}(1/\varepsilon))\le T^*\le
  \exp(\tilde O(\log^{1/5}(1/\varepsilon)))$. The upper bound is a sketch, modulo the failure-rate
  issue in Claim 7.
- **Conditionally:** using the September 2026 OpenAI preprint (unrefereed), the answer to the central
  question is negative; see `2026-12-12-codex-new-r1-c.md`. The codex upper bound
  $\exp(O_p((\log\log(1/\varepsilon))^C))$ also depends on BVW (unrefereed) and an unverified
  shifted-bit lemma.
- **A cleaner route for that upper bound:** prove that BVW's method solves Rubinstein's shifted
  problem with false samples, then apply Rubinstein Theorem 1.2 as a black box.
- **Suggested problem-file updates:**
  - The upper bound should cite Rubinstein (ICALP 2023), modulo Claim 7.
  - The "central question" should note that it is equivalent, up to the shifted/unshifted distinction
    (Claims 3 and 9), to asking whether worst-case trace reconstruction needs $\mathrm{poly}(n)$
    traces.

## References

- Prior attempt: [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md). I checked its Claim 1
  and the converse in its Claim 2 (correct, modulo the cited preprint). I did not check its upper-bound
  alignment argument.
- J. Brakensiek, R. Li, B. Spang, "Coded trace reconstruction in a constant number of traces," FOCS
  2020; arXiv:1908.03996v3.
- I. Rubinstein, "Average-case to (shifted) worst-case reduction for the trace reconstruction
  problem," ICALP 2023, LIPIcs 261:102; arXiv:2207.11489.
- Z. Chase, "New lower bounds for trace reconstruction," Ann. Inst. H. Poincaré Probab. Statist.
  57(2), 2021; arXiv:1905.03031v2.
- N. Holden, R. Lyons, "Lower bounds for trace reconstruction," Ann. Appl. Probab. 30(2), 2020.
- N. Holden, R. Pemantle, Y. Peres, A. Zhai, "Subpolynomial trace reconstruction for random strings
  and arbitrary deletion probability," Math. Stat. Learn. 2020.
- A. McGregor, E. Price, S. Vorotnikova, "Trace reconstruction revisited," ESA 2014.
- A. Tsybakov, *Introduction to Nonparametric Estimation*, Springer 2009, Lemma 2.3.
- OpenAI, "Quantitative lower bounds for trace reconstruction," September 2026 preprint
  (github.com/openai/math), unrefereed.
- A. Burudgunte, P. Valiant, H. Wang, "Quasipolynomial trace reconstruction," arXiv:2607.04073
  (July 2026), unrefereed.
