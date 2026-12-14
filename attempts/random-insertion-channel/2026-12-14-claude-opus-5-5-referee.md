---
problem: random-insertion-channel
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial audit of [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md), the "target". I read the target line by line together with [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md) and [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), and I re-checked its finite ingredients with my own exact and interval-arithmetic code.

**Verdicts.**

| Claim | Verdict |
|---|---|
| Claim 1: exponential convergence of $a_m$ and analyticity of the fair-input rate | **PASS** |
| Claim 2: fair i.i.d. input is strictly suboptimal at every interior $p$ | **PASS** |
| Claim 3: $\Delta(1-q)=(\ln2)Vq^4+o(q^4)$ | **PASS, conditional** on three lemmas imported from the two earlier attempts. I spot-checked those lemmas but did not fully re-derive them. |

**Caveat on Claim 2.** Strictness is only qualitative. With the target's constants the certified gap at $p=1/2$ is $2^{-7.5\times10^7}$.

**Sharpening.** I improve the per-bit constant $\delta$ of Claim 2 from $p^4q^4/(256\ln2)$ to $p^2q^4/(144\ln2)$, which is larger by a factor $16/(9p^2)$. An exhaustive search shows that the three-site pattern pair behind this improvement is optimal among single-pair groups of up to 6 sites. I also make $K$ explicit: $K\le 830.04$ at $p=1/2$. I give a numerical estimate $(\ln2)V\approx1.6$ for the fourth-order coefficient.

## Approach

**Channel model.** The problem file defines the Bernoulli simple-insertion channel. Each input bit survives. With probability $p$ it is followed by one independent fair bit, and otherwise it is emitted alone. Insertions are not geometric and are not duplications (that would be the sticky channel). This is not Gallager's model either, where a bit is replaced by two random bits.

The target uses exactly this model throughout:
- Its mask $A$ marks *missing* insertions, each with probability $q=1-p$.
- An insertion opportunity follows the last bit.
- Mask entropies are computed from the complete output.

The two earlier attempts use the same convention. Tegin–Duman's "simple insertion channel" (arXiv:2411.14771v4, §II) and the VTR insertion channel at $\alpha=1/2$ are the same model.

For each claim I checked the logical structure (what is first order and what is second order), uniformity in $p$, and every inequality. I then wrote independent code: exact integer weights at rational $p$, with all logarithms in `mpmath.iv` interval arithmetic.

## Claims

1. **[proved]** Claim 1 of the target is correct as stated. This covers the identities, the monotonicity $g_m\le g_{m+r}\le f_m$, the bound $a-a_m\le h(\min\{\tfrac12,2e^{-d\rho/8}+2^{1-d\rho/2}\})$ for all $p\in(0,1)$, and real analyticity of $I_U(p)=1-h(p)+a(p)$ on $(0,1)$.
2. **[proved]** Claim 2 of the target is correct. The argument is a large-deviation perturbation that mixes in rare constant blocks. It is not a first-order variation. The mechanism is the following:
   - The first-order variation of the rate around $U$ in the direction $\varphi$ is $\mathbb E_U[\varphi H_N]$. This is nonzero because $H_N$ is not constant.
   - Turning that into a rate gain requires paying the block-splitting constant $K$. The target handles $K$ with a block length $N\ge(2K+1)/\delta$.
   - The resulting gap $\ln2/(4N(2^N-1))$ holds uniformly on compact subintervals of $(0,1)$. It is astronomically small.
3. **[proved]** (referee sharpening) For every $N$ divisible by three and every input word $x$,
   $$H_N(0^N)-H_N(x)\ \ge\ \frac{(G_3(x)\,pq^2/2)^2}{N\ln2},$$
   where $G_3(x)$ counts the groups $(x_{3g+1},x_{3g+2},x_{3g+3})$ with $x_{3g+2}\ne x_{3g+3}$. Consequently Claim 2 holds with $\delta'=p^2q^4/(144\ln2)$ in place of $\delta$, for $N$ a multiple of three.
4. **[proved]** (explicit constants) Summing the Section-1 bound gives $K\le 830.04$ at $p=1/2$, $K\le1106.4$ at $p=1/4$ and $K\le2303.9$ at $p=9/10$. The table below gives the least admissible $N$ and the resulting certified gaps.

   | $p$ | target's $N$ | target's $\log_2$ gap | referee $N$ | referee $\log_2$ gap |
   |---|---|---|---|---|
   | 1/2 | $75{,}456{,}148$ | $\ge -7.546\times10^7$ | $10{,}611{,}021$ | $\ge -1.061\times10^7$ |
   | 1/4 | $3.18\times10^8$ | | $1.12\times10^7$ | |
   | 9/10 | $1.25\times10^{10}$ | | $5.68\times10^9$ | |

5. **[proved, conditional]** Claim 3 of the target holds, provided three ingredients from the earlier attempts are correct:
   - (a) the endpoint localization $\mathbb E_U(f_m-g_m)=O(2^{-m/8})$ for $q\le2^{-128}$ (12-12);
   - (b) the uniform log-moment expansion (12-12);
   - (c) exponential convergence $V_m\to V$ and $V\ge s^2>0$ (12-13, Claim 1).

   I re-derived (a) and found it correct. I checked (c) numerically only. I judge (b) a standard cluster-expansion fact, and its written proof is a sketch.
6. **[heuristic]** $V\approx2.32$, so $\Delta(1-q)\approx1.61\,q^4$. This is a geometric extrapolation of exactly computed $V_m$ for $m\le13$. It is a numerical estimate, not a certified bound.

## Details

### Claim 1 audit (PASS)

**Information identity.**
$$I=n(1-h)+H(S)+\mathbb EH_n-D_Y$$
- $H(Y\mid X=x)=nh(p)+np-H_n(x)$, because the inserted bits are recovered from the mask and the output.
- $H(Y)=H(S)+\mathbb ES-D_Y$.
- $D_Y\le D(P_X\Vert U)$ by data processing, since the length law is input-free.

Script check A confirms the identity in interval arithmetic on 27 random input laws.

**Monotonicity.** Revealing the output length of the first $m$ emissions gives $g_m\le g_{m+r}$. The first $m$ output bits come only from the first $m$ inputs, which gives $g_{m+r}\le f_m$. Both inequalities are confirmed exhaustively in check C for $m\le6$ at $p=1/2$ and $p=1/5$, as is monotone $a_m$.

**Coupling.** The tail swap at the first common cumulative length up to $k=\lfloor m/2\rfloor$ has these properties:
- Positions satisfy $\le 2k\le m$, so the prefix is preserved.
- The prior product weights are preserved.
- $A_1$ is retained, because the meeting index is at least 1.

It is a measure-preserving involution, so the total variation between the joint and product laws is at most $P(\text{no meet})$. Then:
- With $\pi_s=P(A_1=1\mid s)$, one has $\mathbb E_s|\pi-\pi_s|=\mathrm{TV}$ exactly.
- $|h(x)-h(y)|\le h(|x-y|)$ for $|x-y|\le 1/2$.
- Jensen then gives $f_m-g_m\le h(\mathrm{TV})$.

Check C verifies $\mathrm{TV}\le P(\text{no meet})$ in exact rationals and $f-g\le h(\mathrm{TV})$ in intervals, for every $(x,\text{prefix})$ with $m\le6$ (4,068 tests).

**New counting step.** I checked each part of this step and it holds.
- **Binomial count.** Averaged over $x$ and the prefix, the second history has its prior law. The disjoint pairs therefore give $\mathrm{Bin}(d,\rho)$ counts with $\rho=pq/2$ in each orientation.
- **Lower tail.** The Chernoff bound gives $e^{-\mu/8}$.
- **No meeting means one side stays ahead.** The cumulative-length difference changes by at most one per step.
- **Outward flips.** A flip $(1,2)\to(2,1)$ when ahead (or the reverse when behind) raises (lowers) a single intermediate length, keeps the pair's end, and emits the same word $u\,v\,v$. The weights are equal.
- **Comparison graph.** The edges $P_1(i)$–$P_2(i)$, $i=2..k$, come from a strictly increasing injective partial map with no fixed points. So the graph has no directed cycle. Since in- and out-degrees are at most 1, it is a forest with $k-1$ edges, and the equalities cost exactly $2^{-(k-1)}$ under fair output given the mask.
- **Markov step.** Markov's inequality on $\mathbb E[\#\text{candidates}]\le2$ finishes the bound.

Check D verifies "ahead", the forest property, and invariance of the end length, the no-meeting property and the emitted word under every subset of outward flips. This covers all pairs of masks for $k\le10$, with 563,836 flip tests. The maximum of $\#\{\text{no-meet masks}\}\cdot2^{-(k-1)}$ is exactly $1\ (\le 2)$.

**Analyticity.**
- $g_{m+1}-g_m=I(A_1;A_{m+1}\mid Y)$, because revealing $A_{m+1}$ strips the last emission.
- Conditioning on the count gives $\sum_k c_k p^{k}(1-p)^{m+1-k}$ with $c_k\ge0$ independent of $p$.
- On a disk of radius $r$ about $p$ this is at most $(1+r/\min(p,q))^{m+1}(a_{m+1}-a_m)$.
- The terms are summable for small $r$ because $a_{m+1}-a_m\le h(u_m)=O(m e^{-mpq/64})$.

Check E confirms the decomposition and $c_k\ge0$ for $m+1\le5$, at $p=1/3$ and $p=3/4$ (436 tests). The rate $e^{-mpq/64}$ degenerates at the endpoints. The claim is correctly stated as *local* uniformity on $(0,1)$.

### Claim 2 audit (PASS)

**First order or second order?** The rate variation along a density $1+\varepsilon\varphi$ on one block has a first-order term $\varepsilon\,\mathrm{Cov}_U(\varphi,H_N)$ and a second-order divergence cost. So fair input is never a *block*-stationary point once $H_N$ is non-constant. A stationary rate gain is harder, though: superadditivity charges $K$ at every split. The target's construction avoids this by mixing rare constant blocks ($\theta\approx 2^{-N}$), so that only $\approx 2\theta K$ is charged per block.

**Bookkeeping.** I re-derived every step:
- $\mathbb E_U H_\ell\ge \ell a-K$, from monotone $a_m$.
- Superadditivity by revealing the split.
- The per-block total $BNa+B\theta(N\delta-2K)-K$.
- $\chi^2$ divergence $\theta^2(2^N-1)/\ln2$.
- $\theta=\ln2/(2(2^N-1))$, giving $\ln2/(4N(2^N-1))$.

**Hybrid lemma.**
- Zeroing genuine coordinates left to right leaves the joint law of the other coordinates and the length unchanged. The inserted bit at $j$ stays fair given the rest.
- The drop is $h(c'/2+b')-h(c'/2)\ge 2a'b'/\ln2$. This follows from strong concavity on $[c'/2,1-c'/2]$, where $h$ takes equal values at the two endpoints.
- The pattern pair $(2,2,1,1)$ vs $(1,1,2,2)$ at the fifth group coordinate is valid. The paired mass is $p^2q^2/2$ per qualifying group.
- Pairs are disjoint at fixed $j$ because a history has a single group whose fifth coordinate is $j$.
- Cauchy–Schwarz over at most $2N$ steps completes the bound.

Check B verifies the target's inequality exhaustively for $N=4,8$ at $p\in\{1/2,1/3,3/4,9/10\}$. The bound is loose: the actual gap divided by the bound is at least 283.

### Sharpening of Claim 2 (Claim 3 of this file)

Use groups of three input sites with the patterns $(2,1,1)$, emitting $a\,U\,b\,c$, and $(1,1,2)$, emitting $a\,b\,c\,U'$, at the group's third output coordinate $j$.
- **Before $j$:** after zeroing genuine coordinates the outputs read $(0,U)$ and $(0,0)$. So we need $U=0$.
- **At $j$:** the genuine bits are $b$ and $c$. They are opposite when $b\ne c$.
- **After $j$:** the outputs read $c$ and $U'$, so we need $U'=c$. Both groups have total length 4, so all later output agrees.
- **Mass:** each side has mass $pq^2\cdot\tfrac12$.

The disjointness and Cauchy–Schwarz steps are unchanged, giving $H_N(0^N)-H_N(x)\ge (G_3pq^2/2)^2/(N\ln2)$. With $\mathbb E_UG_3=N/6$ and Jensen, $\delta'=p^2q^4/(144\ln2)$.

Check B3 verifies the new inequality exhaustively for $N=3,6$ at the four values of $p$, and for $N=9$ at $p=1/2$ (256 words, using complement symmetry). The minimum ratio of actual to bound is 21.2.

Check P searched every pattern pair on groups of $L\le6$ sites, at $p\in\{1/5,1/2,4/5\}$. The pairs have equal output length, a coordinate that is genuine in both for different indices, and agreement off $j$ after zeroing. The best per-bit mass is always the $L=3$ pair above, with value $pq^2/12$. For comparison the target's $L=4$ pair gives $p^2q^2/16$.

The improvement does not change the qualitative picture, since the gap is still about $2^{-10^7}$. A polynomial-size gap would need either a positive lower bound on the asymptotic variance of $S_{\widetilde g_m}$ at interior $p$, or a proof of fast localization for constant inputs. I did not obtain either.

### Claim 3 audit (PASS, conditional)

**Achievability.** I checked the following:
- The output density $1+\beta W_s(y)$. Given the mask, the map from (input, inserted bits) to output is a bijection, and the mask law is input-free.
- Block-to-concatenation data processing. Because the length is handled by $D_Y$ and not subtracted, no block-length entropy is lost.
- $|\beta Z|\le 6\ln2/16<1/2$.
- The $R$ and boundary error terms.
- The cubic Taylor term $O(q^5m^5)$.

The key step is the swap involution: swap the first unequal pair among (first $t$, last $t$) mask bits. It preserves probability and count, and it shifts every genuine position used by the score uniformly by $\pm1$. Windows read under the two masks share a coordinate only at a missing insertion. Jensen then gives $\mathbb EW^2\le\sigma^2/2+\mathbb E[Z_AZ_{A'}]/2$.

The mechanism is a parity effect:
- $\mathbb E[Z_AZ_{A'}]\approx V\cdot\#\{\ell: c_A(\ell)-c_{A'}(\ell)\ \text{even}\}$.
- $P(\text{even})=\tfrac12(1+(\mathbb E(-1)^{c_A(\ell)})^2)\to\tfrac12$ once the margin $t=\lceil m/q\rceil$ kills $(1-2q)^t$.

So the output divergence is half the input divergence at leading order, and $\beta=2(\ln2)q^2$ gives $2(\ln2)V-(\ln2)V=(\ln2)V$. This agrees with the converse. That agreement is a strong consistency check: the converse's optimal output tilt $2^{S_v}$ and $\beta W$ are asymptotically perfectly correlated.

Check M verifies the Jensen inequality and the cross-moment bound $|\mathbb E Z_AZ_{A'}|\le(\#\text{defects}+1)r^2\|w\|_\infty^2$ exactly, with Walsh coefficients as fractions, for $n=10,12,14$. The printed ratios $\mathbb EW_k^2/\sigma^2$ fall below $1/2$ at mid-range counts for these short blocks. This is a boundary effect: windows straddling defects lose correlation. It is not a contradiction, because the asymptotic regime has $k/N\approx q\to0$ and straddling windows are an $O(qm)$ fraction.

**Converse.** This is the converse of 12-13 §4 with explicit remainders:
- $T(\mathrm{Id}-E+E^2-E^3)=\mathrm{Id}-E^4$.
- Hölder with $\eta=qm^3$, for which $br\|z\|_\infty=O(1/m)$.
- Per-output-site variance $V_m$ of $Bw$, with output length factor $2-q$.

All remainders are $o(q^4)$; I get $O(q^5\log^6(1/q))$, which is within the stated $\log^8$.

**Imported ingredients.**
- (a) **Localization (12-12): re-derived, correct.** Defects above $m/64$ cost $2^mq^{m/64}$. Otherwise there are at most $2^{mh(1/64)}$ masks, against $2^{-(k-1)}$ per mask.
- (b) **Log-moment expansion (12-12): standard, but the written proof is a sketch.** It is the analyticity of the pressure of a finite-range potential with a small sup norm, via block cluster expansion.
- (c) **$V_m\to V$ exponentially and $V\ge s^2>0$ (12-13): checked numerically only.** Code L computes $\lambda_m=\binom m2H_2-m(m-1)H_1$ exactly by enumeration, in float64. It confirms the following:
  - $H_1$ is identical for all words, with one posterior-count class for every $m\le13$.
  - $s_m$ is increasing to about $1.28$, consistent with the proved bound $s\ge(139264\ln2)^{-1}\approx1.0\times10^{-5}$.
  - $V_m\ge s_m^2$.
  - The $V_m$ increments decay geometrically with ratio about $0.62$.

  The computed values are:

  | $m$ | 9 | 10 | 11 | 12 | 13 |
  |---|---|---|---|---|---|
  | $V_m$ | 1.9496 | 2.0848 | 2.1724 | 2.2275 | 2.2614 |
  | $s_m$ | 1.2093 | 1.2408 | 1.2599 | 1.2711 | 1.2777 |

  Extrapolation gives $V\approx2.32$ and $(\ln2)V\approx1.61$ (Claim 6, heuristic).

**Exposition defects (not errors).**
- The target imports three lemmas by cross-reference to unrefereed files.
- Several bounds are given without derivation: $\sigma^2/N=V_m+O(\cdot)$, the fourth-moment count, and "expansion through two defects".
- The phrase "closed form" in the summary overstates. The result identifies the coefficient as $(\ln2)V$ with $V$ a convergent covariance series, not a closed-form number.

### Primary-source log (versions read)

- **Tegin–Duman**, arXiv:2411.14771**v4** (18 Dec 2025; journal DOI 10.1109/TIT.2025.3644665, volume and pages not checked), read in full.
  - §II "simple insertion channel" is this model.
  - Thm 3 gives $C=1+\alpha\log\alpha+G_1\alpha+O(\alpha^{3/2-\epsilon})$, with i.i.d. achievability (Lemma 10).
  - The paper states that capacity "differs only in the higher order terms" from i.i.d. rates. It makes no suboptimality, analyticity, or $\alpha\to1$ claim.
- **Tegin–Duman**, arXiv:2504.14035**v2**: the conference version of Thm 3.
- **Kanoria–Montanari**, arXiv:1104.5546**v1** (full version of IEEE T-IT 59(10):6192–6219, 2013).
  - Thm 1.1 covers the deletion channel. Bernoulli(1/2) loses $\Omega(d^2)$ (Thm 6.1 and Remark 6.2), so i.i.d. is suboptimal only for small $d$.
- **Drmota–Szpankowski–Viswanathan**, ISIT 2012 (authors' PDF): Thm 3 implies i.i.d. is suboptimal for deletions near $d=1$.
- **Rahmati–Duman**, arXiv:1101.1310**v4** (= T-IT 59(9):5534–5546, 2013).
  - It uses Gallager's model, not this one.
  - The i.u.d. rate is only lower-bounded (Lemma 3).
- **Venkataramanan–Tatikonda–Ramchandran**, arXiv:1102.5112**v4** (T-IT 59(11), 2013): Markov lower bounds for this model at $\alpha=1/2$.
- **Cheraghchi–Ribeiro**, arXiv:1910.07199**v2** (T-IT 67(6), 2021): survey.
- **Han–Marcus**, T-IT 52(12), 2006 (arXiv math/0507235): HMM analyticity, which does not cover synchronization channels.
- **Metadata only** (full texts not read): Gallager 1961 Lincoln Lab report; Mitzenmacher–Drinea T-IT 52(10) 2006; Drinea–Mitzenmacher T-IT 53(8) 2007; Kirsch–Drinea T-IT 56(1) 2010; Kalai–Mitzenmacher–Sudan ISIT 2010; Iyengar–Siegel–Wolf IEEE Trans. Magn. 47(1) 2011; Castiglione–Kavcic ITW 2015; Cheraghchi J. ACM 66(2) 2019; Ramezani–Ardakani IEEE Trans. Commun. 61(3) 2013 (duplication only).
- **2018–2026 sweep.** No pre-emption found for:
  - (a) strict i.i.d. suboptimality at all interior $p$ (or all $d$ for deletions);
  - (b) analyticity of the i.i.d. rate;
  - (c) a $(1-p)^4$ gap law.

  Two recent preprints were seen as abstracts only: arXiv:2612.17815v1 (deletion i.i.d. rate as retention tends to 0) and arXiv:2611.36585v1 (high-deletion lower bounds).
- **Not accessed:** IEEE Xplore published versions (arXiv versions used).

### Scores (IEEE T-IT bar), for a manuscript built on these results

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 for Claims 1–2; 3/5 for Claim 3 | Capped at 4 with Lean pending. Claim 3 rests on the imported lemmas. |
| Novelty | 3/5 | No prior proof found of strict i.i.d. suboptimality at *every* interior parameter for any synchronization channel, nor of analyticity of the i.i.d. rate. The coupling, flip-counting and parity-swap tools are new as far as I can tell. |
| Significance | 3/5 combined; 2/5 for Claim 2 alone | Claim 2 alone is qualitative with a $2^{-10^7}$ gap. Claim 3 is the first exact beyond-i.i.d. coefficient for an insertion channel, but at a degenerate endpoint where $C\to1$. |
| Exposition | 2/5 as written | Too dense, with cross-file dependencies. A full rewrite is needed. |

### Strongest case for rejection

1. **Interior capacity is untouched.** The headline interior result proves $C>I_U$ by $2^{-10^7}$ bits. That is a statement about the *non-optimality of one input law*, and it gives no usable bound on capacity. Any numerical Markov lower bound beats the fair-input lower bounds by many orders more, although without rigor about the *exact* fair rate.
2. **Claim 3 is an endpoint result built on unrefereed lemmas.** It holds near $p=1$, where the channel degenerates and $\Delta=\Theta(q^4)$. Its proof rests on three lemmas from unrefereed sources, one of which (the log-moment expansion) is only sketched. The coefficient $V$ is defined as a limit and is not evaluated rigorously.
3. **Analyticity is a by-product.** It follows from a Bernstein-positivity trick and exponential convergence, and some referees would see it as expected.

## Verification

All checks are my own code. None of the target's scripts were imported. Run from the repository root with a Python that has `mpmath` and `numpy` (here, the scratch venv):

```sh
python -B attempts/random-insertion-channel/code/referee_exact_checks.py      # A,B,C,E (~50 s)
python -B attempts/random-insertion-channel/code/referee_structure_checks.py  # D,P,M,K (~4 s)
python -B attempts/random-insertion-channel/code/referee_lambda_numerics.py 13 # L (~80 s)
```

**Results.** Every check passed:
- A: 27 interval identity checks.
- B: 1,632 exhaustive word checks of the constant-word lemma (4-groups and 3-groups).
- C: 4,068 coupling, TV and monotonicity checks.
- E: 436 Bernstein-decomposition checks.
- D: 563,836 flip and forest checks.
- M: exact second-moment checks for $n\le14$.

**Precision.** Checks A, B, C and E are certified: exact integer weights, with all logarithms in interval arithmetic. Checks M and D are exact. K uses 40-digit arithmetic with a crude tail bound of order $10^{-22}$. L is float64 and only estimates a limit.

**What the finite tests do not establish.** They check ingredients only. The asymptotic statements and the strict inequality for infinite $N$ rest on the arguments audited above.

## Dead ends

- I tried to replace the rare-constant-block construction by direct tilting with $2^{S_{\widetilde g_m}}$, which avoids splitting. This gives $\Delta\ge(a_m-a)+\lim n^{-1}\log_2\mathbb E_U2^{S_{\widetilde g_m}}$. It needs a lower bound on the asymptotic variance of $S_{\widetilde g_m}$ that beats $a-a_m$, and I have no such interior bound.
- Using windows $g_m(0^m)$ instead of $H_N(0^N)$ fails for a different reason. Localization for constant inputs is not covered by the fair-input counting argument, because the equality tests are automatically satisfied.

## Recommendation

**Draft as Note.** Novelty is 3 and Significance is 3 for the combined results.

A manuscript may include:
- **Claim 1** (exponential convergence and analyticity of the fair-input rate on $(0,1)$).
- **Claim 2** with the referee constant $\delta'=p^2q^4/(144\ln2)$ (strict suboptimality at every interior $p$, with explicit $N$ and $K$).

**Claim 3** may be included only if the manuscript proves ingredients (a)–(c) in full, in particular the log-moment expansion and $V_m\to V$, and an independent check of 12-13 Claim 1 is logged. Otherwise it should appear as a remark or conjecture-level statement, together with the numerical estimate $(\ln2)V\approx1.6$ labelled as such.

The 12-12 claim that Tegin–Duman's linear coefficient is off by a factor needs its own audit before it can be cited.

## References

- Target and prior attempts: [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md), [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md).
- Code: [referee_exact_checks.py](code/referee_exact_checks.py), [referee_structure_checks.py](code/referee_structure_checks.py), [referee_lambda_numerics.py](code/referee_lambda_numerics.py).
- Literature as in the primary-source log above.
