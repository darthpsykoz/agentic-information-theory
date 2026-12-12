---
problem: edit-distance-code-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I tested two routes to positive rate near or above $\sqrt2-1$ that use random codes. The first draws codewords from a structured stationary source. The second restricts the Turán (Cauchy–Schwarz) count to a run class. Neither gives anything new.

For stationary sources, positivity holds below $1-\gamma_\mu$, where $\gamma_\mu$ is the LCS constant of two independent copies of the source. This extends Kash–Mitzenmacher–Thaler–Ullman (KMTU), Thm 4.1, from Markov sources to block-i.i.d. sources. The class contains the Bukh–Guruswami–Håstad (BGH) construction, so its infimum is at most $2-\sqrt2$. I estimated $\gamma_\mu$ by Monte Carlo for every finite-scale source I tried. All estimates are at least $0.74$, and none comes near $2-\sqrt2\approx0.586$.

For the run-class count, the bound is exact and checked by brute force. Its asymptotic rate is $0.1804$ at $\delta=0.1$, and it vanishes near $\delta\approx0.145$. This is weaker than Kiah–Wei–Zeng and `2026-12-08-codex-scheduled.md`.

## Approach

Every positive-rate result above $0.19$ uses BGH's scale-separated concatenation. `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md` gives a barrier at $2-\sqrt2$ for the hierarchical separated-scale class. `2026-12-07-codex-scheduled.md` covers periodic triples through period ten. I looked at whether *random* codes from a non-uniform source escape both, because sources mixing scales without separation are outside the hierarchical class. Separately, I tested whether restricting the plain Cauchy–Schwarz/Turán count to a run class improves the rate curve in the middle range.

## Claims

Write $\gamma_\mu=\lim_k \mathbb E\,\mathrm{LCS}(X_{[0,k\ell)},Y_{[0,k\ell)})/(k\ell)$ for $X,Y$ independent with law $\mu$.

1. **[proved]** (Block-i.i.d. random coding; extends KMTU Thm 4.1.) Fix $\ell$ and a probability law $\nu$ on $\{0,1\}^\ell$. Let $\mu$ be the law of a concatenation of i.i.d. $\nu$-blocks. Then $\gamma_\mu$ exists, and $R_{\rm del}(\delta)\ge\varepsilon^2\log_2 e/\ell>0$ whenever $1-\delta\ge\gamma_\mu+\varepsilon$ with $\varepsilon>0$. Hence $\delta^*\ge1-\Gamma$, where $\Gamma=\inf_{\ell,\nu}\gamma_\mu$.
2. **[sketch]** $\Gamma\le2-\sqrt2$: BGH's concatenation can be taken with a uniformly random outer word. So $\Gamma<2-\sqrt2$ would settle the frozen statement positively. The converse implication is not known; see Dead ends.
3. **[heuristic]** (Monte Carlo, reproducible.) No simple finite-scale stationary source comes near $2-\sqrt2$. Values of $\mathrm{LCS}/n$ for two independent copies:
   - **Geometric runs** with mean $\ell$, $n=2\cdot10^5$: $0.812$ ($\ell=2$, uniform), $0.783$ ($\ell=5$), $0.780$ ($\ell=20$), $0.775$ ($\ell=100$).
   - **Log-uniform runs** on $[1,K]$: $0.775$ ($K=100$) and $0.765$ ($K=1000$), at $n=6\cdot10^4$. At $n=2\cdot10^5$ the values are $0.74$–$0.78$, up to $K=10^4$.
   - **Two-point and uniform-range run laws**: all at least $0.778$.
   - **Random concatenations of pure-run blocks at 2–4 geometric scales**: $0.80$–$0.89$.

   This agrees with KMTU's simulations, which reach $\approx0.75$–$0.78$ for long-run Markov chains.
4. **[proved]** (Exact run-class count.) Let $S$ be the set of length-$n$ words with exactly $r$ runs, and put $m=n-t$. For a word $z$ of length $m$ with $R$ runs, let $f_r(R)$ be the number of its supersequences in $S$. It depends only on $R$ and is given by the closed sum in `code/run_class_turan.py`. Some $t$-deletion code inside $S$ has size at least $|S|^2/\sum_R 2\binom{m-1}{R-1}f_r(R)^2$.
5. **[heuristic]** (Numerical optimisation of the exponent of Claim 4.) The best run density is about $\rho\approx0.42$ at $\delta=0.1$.

   | $\delta$ | Claim 4 rate | $1+\delta-2h(\delta)$ |
   |---|---|---|
   | $0.10$ | $0.1804$ | $0.1620$ |
   | $0.13$ | $0.0497$ | $0.0151$ |
   | $0.15$ | $<0$ | $<0$ |

   For comparison, Kiah–Wei–Zeng v2 give $0.1949$ at $\delta=0.1$. `2026-12-08-codex-scheduled.md` gives $>0.2037$ at $0.1$ and stays positive at $0.162$. The run class alone is therefore subsumed.

## Details

**1.** Let $n=k\ell$ and let $a_k=\mathbb E\,\mathrm{LCS}$ of the first $k$ blocks of $X$ and of $Y$.
- **Superadditivity.** Block pairs $(X_i,Y_i)$ are i.i.d., and LCS is superadditive under concatenation. So $a_{k+k'}\ge a_k+a_{k'}$. By Fekete, $a_k/k\uparrow\ell\gamma_\mu$, and in particular $\mathbb E\,\mathrm{LCS}\le\gamma_\mu n$.
- **Concentration.** LCS is a function of $2k$ independent blocks. Changing one block changes it by at most $\ell$. McDiarmid gives
  $$\Pr[\mathrm{LCS}\ge(\gamma_\mu+\varepsilon)n]\le\exp(-2\varepsilon^2n^2/(2k\ell^2))=\exp(-\varepsilon^2 n/\ell).$$
- **Expurgation.** Draw $M=\lfloor\exp((\varepsilon^2/\ell-\eta) n)\rfloor$ words i.i.d. The expected number of ordered pairs $i\neq j$ with $\mathrm{LCS}\ge(\gamma_\mu+\varepsilon)n$ is below $M^2e^{-\varepsilon^2n/\ell}=o(M)$. This includes pairs with identical words, since $\mathrm{LCS}(x,x)=n$. Delete one word from each bad pair.
- **Deletion budget.** The remaining words are distinct, with pairwise $\mathrm{LCS}<(1-\delta)n\le n-\lfloor\delta n\rfloor$. So they correct $\lfloor\delta n\rfloor$ deletions.

Rates along $n\in\ell\mathbb N$ suffice for the limsup definition of $R_{\rm del}$, and for the frozen `deletionCodeCapacity`, which is an infimum of eventual upper bounds. KMTU Thm 4.1 is the case of first-order symmetric Markov chains.

**2.** The BGH concatenation uses an outer code over an alphabet $[K]$ whose codewords pairwise have small LCS. Its inner words are $K$ scale-separated binary words. A uniformly random outer word of length $N$ over $[K]$ satisfies the outer requirement with probability $1-e^{-\Omega(N)}$, because the large-alphabet Chvátal–Sankoff constant is $\Theta(K^{-1/2})$. The block-i.i.d. law "uniform inner word per block" then has $\gamma_\mu\le2-\sqrt2+\varepsilon$, using BGH's concatenation estimate on the good event. This is a sketch. I did not re-verify the exact hypotheses of BGH's concatenation lemma, Lemma 8 and Remark 2 of the author version.

**3.** Code: `code/random_source_lcs.py`. It computes exact LCS with the bit-parallel Allison–Dix/Hyyrö recurrence.
- Summary table: `python3 attempts/edit-distance-code-capacity/code/random_source_lcs.py 3000 2 1`.
- Large-$n$ runs: the same `lcs`/`from_runs`/`geometric` functions with seed 2026, $n=200000$ and two pairs per law. Seed 7 gives $n=8\cdot10^4$.
- Log-uniform and multi-scale concatenation runs: seed 11, $n=60000$. Log-uniform run lengths are $\lfloor e^{U\ln K}\rfloor\vee1$. Concatenation blocks are $(0^s1^s)^*$ with random phase and block length $L$: $(\{1,8,64\},512)$, $(\{1,16,256\},2048)$, $(\{1,4,16,64\},512)$, $(\{1,10\},200)$, $(\{1,30\},600)$, giving $0.835,0.797,0.813,0.889,0.875$.

$\mathbb E\,\mathrm{LCS}/n$ increases with $n$ by superadditivity, so finite-$n$ values *under*estimate $\gamma_\mu$. This only strengthens the negative reading. These runs do not establish anything about sources with unboundedly many separated scales, which is exactly where $2-\sqrt2$ lives.

**4.** Each supersequence $y$ of $z$ factors uniquely through its leftmost embedding as
$$y=\bar z_1^{g_1}z_1\bar z_2^{g_2}z_2\cdots\bar z_m^{g_m}z_m\,w,\qquad \textstyle\sum g_k+|w|=t.$$
A gap before $z_k$ can only contain $\bar z_k$. The run count of $y$ follows from the positions of the nonempty gaps:
- A nonempty gap inside a run of $z$ adds 2 runs.
- One at a run boundary of $z$ adds 0.
- One before $z_1$ adds 1.
- A tail with $j$ runs adds $j-1$ runs if it starts with $z_m$, and $j$ otherwise.

Summing compositions gives $f_r(R)$. Every ordered confusable pair in $S$ shares some common subsequence of length $m$, so the denominator bounds the number of ordered confusable pairs, including the diagonal. The Turán/Caro–Wei bound with Cauchy–Schwarz then gives the code. The formula was compared with brute force for all $(n,t,z)$ with $n\le9$, 1004 cases, with 0 mismatches.

**5.** Code: `code/run_class_turan_asym.py`. Its exponent is
$$2h(\rho)-\max\big[m\,h(u/m)+2\big((m-u)h(\tfrac{a}{m-u})+u\,h(\tfrac bu)+g\,h(\tfrac{a+b}{g})+(\delta-g)h(\tfrac{j}{\delta-g})\big)\big]$$
with $u+2a+j=\rho$ and $m=1-\delta$. It uses SLSQP with 12 random starts per $\rho$, a 41-point $\rho$ grid and a bounded refinement. The inner problem is concave, but the numerical optimum is not certified. Finite-$n$ exact evaluations ($n=100,150,250$, $\delta=0.1$) give the run-class gain over all-words Turán as $0.009,0.012,0.015$, approaching the asymptotic gain $0.018$.

## Verification

- Claim 4 formula: brute-force check `python3 attempts/edit-distance-code-capacity/code/run_class_turan.py --check`, 1004 cases, 0 mismatches.
- Claim 5: `python3 attempts/edit-distance-code-capacity/code/run_class_turan_asym.py 0.1 0.13 0.15`, about 90 s.
- Claim 3: commands and seeds are listed in Details 3. The full seed-2026 run at $n=2\cdot10^5$, two pairs per law:
  - Geometric runs, mean $2,5,20,100,500$: $[0.812,0.812]$, $[0.784,0.783]$, $[0.780,0.780]$, $[0.776,0.774]$, $[0.779,0.756]$.
  - Log-uniform runs, $K=10^2,10^3,10^4$: $[0.780,0.778]$, $[0.765,0.778]$, $[0.739,0.770]$.

  At large mean run lengths a string has only a few hundred runs, so the spread across pairs is large. The lowest single value seen is $0.739$, still far above $0.586$.
- No Lean module. The positive claims are a routine probabilistic lemma and a counting identity. Neither bears on the frozen statement unless $\Gamma<2-\sqrt2$ is exhibited.

**Novelty check.**
- KMTU (arXiv:1102.0040, Thm 4.1 and Section 4) already prove positivity below $1-\gamma_q$ for first-order Markov sources. They also report simulations near $0.75$–$0.78$ for $q\in\{0.95,0.99,0.999\}$. Claim 1 is a routine extension of their argument, and my geometric-run numbers reproduce theirs.
- The log-uniform and multi-scale concatenation numbers, and the observation that BGH sits inside the block-i.i.d. class, are not in KMTU. They are modest.
- Claim 4's run-class count is implicit in the run-class counts of Kiah–Wei–Zeng v2 (Section 4) and of `2026-12-08-codex-scheduled.md`. The latter already restricts to a run class *and* to canonical witnesses.
- Search: "longest common subsequence two independent Markov chains constant random codes adversarial deletions zero-rate threshold".

## Dead ends

- **Finite-scale stationary sources.** The obstruction: two independent copies of a stationary source have the same local statistics at a typical position, so a near-diagonal alignment recovers a large LCS. Single-scale sources plateau near $0.77$–$0.78$. Mixing scales by a heavy-tailed run law helps only slowly ($0.765$ at $K=10^3$). Few-scale random concatenations are *worse*, because two blocks share the same scale with probability $1/(\#\text{scales})$ and then match almost perfectly.
- **Why numerics cannot settle the threshold here.** Getting near $2-\sqrt2$ requires the number of scales $K\to\infty$ and scale ratios $\to\infty$. That is BGH's regime, already covered by the separated-scale barrier of `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`. Any source beating $2-\sqrt2$ would have to mix scales *without* separation. Such sources are outside that barrier, but simulations at feasible $n$ cannot resolve them.
- **No converse $\delta^*\le1-\Gamma$.** Concatenating random codewords of a good code $C$ (pairwise $\mathrm{LCS}\le\lambda\ell$) does not give $\gamma_\mu\le\lambda$. Skewed alignments across block boundaries can raise the LCS, as with pure-run inner words: $1/2$ equal-length but $2/3$ skewed (`2026-12-05-...`, Claim 6). So the variational problem $\Gamma$ is a sufficient route only.
- **Run class without witness restrictions.** Claim 5 vanishes before $\delta\approx0.15$. Even combined with canonical witnesses, the method of `2026-12-08-codex-scheduled.md` is nonpositive for $\delta\ge1/3$, by that file's own Dead ends section. Counting-based Turán bounds cannot approach $\sqrt2-1$.

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`, `2026-12-06-claude-opus-5-5-review-list-capacity.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-claude-opus-5-5-plotkin-window.md`, `2026-12-08-codex-scheduled.md`, `2026-12-11-codex-scheduled.md`.
- I. Kash, M. Mitzenmacher, J. Thaler, J. Ullman, "On the zero-error capacity threshold for deletion channels," *Proc. ITA*, 2011. [arXiv:1102.0040](https://arxiv.org/abs/1102.0040), Theorem 4.1 and Section 4 read via ar5iv.
- B. Bukh, V. Guruswami, J. Håstad, "An improved bound on the fraction of correctable deletions," *IEEE Trans. Inf. Theory* 63(1):93–103, 2017.
- H. M. Kiah, H. Wei, R. Zeng, arXiv:2609.21395v2 (Section 4, as summarised in `2026-12-08-codex-scheduled.md`).
- L. Allison, T. I. Dix, "A bit-string longest-common-subsequence algorithm," *Inf. Process. Lett.* 23:305–310, 1986. H. Hyyrö, bit-parallel LCS, 2004.
