---
problem: perfect-k-hashing-asymptotic-rate
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-13-claude-opus-5-5-spherical-upper-bounds.md`. I wrote it in a fresh context and did not reuse the attempt's scripts.

**The main theorem holds.** I found no mathematical gap in Claims 1–3: $R_k\le\rho_k$, where $\rho=(k-1)K(1-\rho/\mathrm{FK}_k)$.

**The crux.** The question was how a weighted-distance condition becomes a minimum-angle spherical code. Two facts settle it:
- Claim 2 is a per-pair (minimum) distance bound. It is not an average.
- Claim 3 handles the mean-square norm by keeping, via Markov's inequality, a constant fraction of the codewords. It then lifts them by one coordinate to the sphere.

So Kabatiansky–Levenshtein (KL) applies to a genuine code with all inner products at most $s$, and no Delsarte or average-distance version is needed.

**Repairs needed.**
- The "best published" values from Della Fiore–Costa–Dalai (DFCD) are misread. The trailing digit in 0.168941, 0.084751, 0.040901 and 0.018891 is a superscript footnote marker. The published values are 0.16894, 0.08475, 0.04090 and 0.01889. All verdicts and margins survive with tiny changes.
- The novelty statement should credit DFCD §5 with the anchor-averaging step, which they use near uniform frequencies.

**Certified numbers.** My own interval arithmetic certifies the improvements for $k=5,7,8,9,\dots,12$. It also certifies $k=13$, which the attempt did not list.

**Paper-worthiness.** This is a correct, new and unconditional method with small numerical gains (0.2–1.6%). It is at the level of a Note, not yet a Full Paper, and is subject to the Lean gate.

## Approach

1. I read `AGENTS.md`, the template, the problem file, both attempts in this directory, and the target's code.
2. I obtained primary sources from arXiv. Versions read:
   - DFCD, "Improved bounds for $(b,k)$-hashing," arXiv:2012.00620**v3** (22 Mar 2022), §§1–2 and 5, Tables 1–4. I examined the PDF glyph bounding boxes of Table 1 with `pdftotext -bbox`.
   - Della Fiore–Costa–Dalai, "New upper bounds for $(b,k)$-hashing," arXiv:2101.10916v1 (the ISIT 2021 version), Tables I–II.
   - Guruswami–Riazanov, arXiv:1805.04151v1: abstract and Theorem 1.
   - Costa–Dalai, arXiv:2002.11025v1, Theorem 1.
   - Cohn–Zhao, arXiv:1212.5966, Eq. (2.6) and the surrounding text.
   - Xing–Yuan, arXiv:1908.08792, Theorem 5.3 and Corollary 6.2.
   - Li–Shi, arXiv:2611.08230v1: §1.1 (history of the upper bounds) and Eq. (11).
   - Della Fiore–Dalai, arXiv:2401.16288v3 and arXiv:2505.05239, both on linear codes only, to check novelty.
3. **Not read first-hand:**
   - Fredman–Komlós 1984, Körner–Marton 1988 and Arikan 1994, which are paywalled. Their content as used here is standard and is restated in DFCD §2.
   - Kabatiansky–Levenshtein 1978 itself. I used its statement as given in Cohn–Zhao, which cites KL78, Theorem 4.
   - The journal version of DGR.
4. I checked the proof line by line, re-derived the identities symbolically, and ran sanity checks on actual small perfect hash codes. I re-certified the bounds with an independent interval implementation. All of this is in `code/referee_spherical_checks.py`.

## Claims

1. **[proved]** *Claim 1(a) (Hansel-average weight = $(k-3)!\,\partial_a\partial_b e_{k-1}$).* **CONFIRMED.**
   - The counting argument is correct: each $(k-3)$-subset arises from exactly $k-3$ pairs $(T,c)$.
   - It uses $\sum_c f_c=1$, which holds for coordinate distributions.
   - I verified it independently with sympy for $k=4,\dots,8$ (check A).
2. **[proved]** *Claim 1(b) (embedding lemma).* **CONFIRMED.**
   - *Step 1.* The Newton/Gårding inequality $E\,x^\top Hx\le\frac{m-1}{m}(d\cdot x)^2$ is equivalent to concavity of $e_m^{1/m}$ on $\mathbb R^k_{>0}$ (Marcus–Lopes). The direction of Newton's inequality is correct, and it holds for degree below $m$ as well. My check D finds the matrix PSD at 420 points with 40-digit precision, including near-boundary points.
   - *Step 2.* The identity $\sum_{a\ne b}x_ax_b(v_a-v_b)^2/2=-(v\cdot x)^2$ for $x\perp\mathbf 1$ is correct, and Schoenberg's theorem applies. The cost identity $\frac12\sum f_af_bD_{ab}=\frac{(k-2)!}{2(k-1)}\sum_af_ad_a^2/E$ is exact: the $(k-1)!E$ terms cancel. I verified it symbolically for $k=4..7$ (check B).
   - *Step 3.* I re-derived the AM–GM identity in triple-sum form. That form makes it a sum of termwise-nonnegative AM–GM brackets. It holds exactly for $n=3..8$ (check C). Maclaurin's inequality is applied in the correct direction.
   - *Boundary.* The limit argument is sound. The mass of support symbols is bounded below, and the mean-zero condition passes to the limit because $f_a^{(j)}\|v^{(j)}(a)\|\le\sqrt{f_a^{(j)}\mathrm{FK}/2}\to0$. Mean zero is not needed downstream anyway.
3. **[proved]** *Claim 2 (weighted Hansel distance).* **CONFIRMED.**
   - The survivor argument is correct. The separating coordinate of $\{x,y,z,u,w\}$ must lie in $A$, and there $u_i,w_i$ are the two unused symbols, which cannot both equal $r_i$.
   - The step "$\sum_u2^{-\tau_u}\le1$, then Jensen" is correct. The count $\sum_u\tau_u=M\sum_{i\in A}(1-\cdots)$ is exact, because the fixed words contribute $0$.
   - The bound on the anchor-pattern probability, $\prod_j Mf_{c_j}/(M-2)_{k-4}\le\prod_jf_{c_j}(M/N)^{k-4}$, is correct. Patterns with repeated symbols, or with symbols colliding with $x_i,y_i$, contribute $0$ (the coordinate is not in $A$), and all summands are nonnegative.
   - The inequality holds for **every** pair $x\ne y$. It is a minimum-distance statement.
   - *Check E.* The inequality holds, with slack ratio at least $1.38$, on 17 random perfect 4- and 5-hash codes ($M=7,8,9$) pruned to locally minimal length $n=7..19$. The assembled embedding also satisfies $\|V(x)-V(y)\|^2\ge$ RHS and mean $\|V\|^2\le n\,\mathrm{FK}/2$; the ratio is $0.85$–$0.92$.
4. **[proved]** *Claim 3 (main theorem $R_k\le\rho_k$).* **CONFIRMED.** This is the crux the commissioning brief asked about.
   - Claim 2 gives a minimum squared distance $h_n$ for all pairs.
   - Markov's inequality keeps at least an $\eta/(A+\eta)$ fraction of the codewords with $\|V\|^2\le(A+\eta)n$. This loses no rate.
   - The lift $(V,\sqrt{(A+\eta)n-\|V\|^2})$ puts these points on a sphere of radius $\sqrt{(A+\eta)n}$ and does not decrease distances. So **every** pairwise inner product of the normalized points is at most $1-h_n/(2(A+\eta)n)$.
   - KL (Cohn–Zhao (2.6); valid for $0<\theta<\pi/2$, for codes with all angles at least $\theta$) therefore applies directly in dimension $(k-1)n+1$. No pruning beyond Markov, and no average-distance LP, is needed.
   - The fixed-point and contradiction argument is correct. It does not even need $R\le\mathrm{FK}_k$: with $s=1-\rho_k/\mathrm{FK}_k\in(0,1)$ it yields a contradiction directly. Here $\theta\approx82^\circ$ for $k=5$, so KL (2.6) is used inside its range.
   - **Corollary I add:** since $K(0^+)=0$, $\rho_k<\mathrm{FK}_k$ for every $k\ge4$. This is an explicit, effective proof that Fredman–Komlós is not tight for every $k\ge4$. It is independent of the Guruswami–Riazanov (GR) conjecture later settled by Costa–Dalai.
5. **[proved]** *Claim 4 (certified numbers).* **CONFIRMED WITH REPAIRS** to the comparison values; the bounds themselves are unaffected.
   - *Certified brackets.* Check F uses mpmath.iv at 256 bits, an independent sin θ form of $K$, and a two-sided bracket:

     | $k$ | certified $\rho_k\in$ | best published (corrected) | gain |
     |---|---|---|---|
     | 5 | [0.166407891, 0.166407895] | 0.16894 (DFCD Table 1) | 0.00253 (1.50%) |
     | 6 | [0.0852335750, 0.0852335767] | 0.08475 (DFCD) | none |
     | 7 | [0.0408224548, 0.0408224556] | 0.04090 (DFCD) | 7.75e-5 (0.19%) |
     | 8 | [0.0186908909, 0.0186908913] | 0.01889 (DFCD) | 1.99e-4 (1.05%) |
     | 9 | [0.00829112494, 0.00829112510] | 8.4288e-3 (GR, DFCD Table 3) | 1.63% |
     | 10 | [0.00359342410, 0.00359342417] | 3.6287e-3 | 0.97% |
     | 11 | [0.00153006835, 0.00153006838] | 1.53895e-3 | 0.58% |
     | 12 | [6.4246497e-4, 6.4246498e-4] | 6.44678e-4 | 0.34% |
     | 13 | [2.66730184e-4, 2.66730190e-4] | 2.672760e-4 | 0.20% (new row) |

   - *The DFCD misreading.* DFCD Table 1's "Our method" column prints 5-decimal values followed by superscript footnote markers 1/2. Glyph bounding boxes show "0.16894" plus a raised, smaller "1". The ISIT version (2101.10916, Table II) independently lists 0.16894, 0.08475, 0.04090 and 0.01889. The attempt reads them as 0.168941, 0.084751, 0.040901 and 0.018891 in the Summary, the Claim 4 table, Details §4 and the "Recommended problem-file update".
   - *Rounding.* DFCD values are "rounded upwards", so the true values could be lower by up to $10^{-5}$. Even at $k=7$, $\rho_7<0.0408225<0.04089$, so the improvement survives the rounding.
   - *k=4 row wording.* "below the repository's 0.2879" is backwards: $0.292516>0.2879$, so it is weaker.
   - *Where the comparators come from.* The GR comparators for $k\ge7$ are GR's method made effective by Costa–Dalai's proof of the GR polynomial conjecture. GR v1 itself gives numbers only for $k=5,6$ (0.190825, 0.0922787). This does not change the comparison.
6. **[heuristic]** *Claim 5 (asymptotic gain).* **CONFIRMED AS A HEURISTIC.** The small-$s$ expansion $K(s)\approx\frac{s^2}{4}\log_2\frac{4e}{s^2}$ is correct. The claim "probably beats all published bounds for every $k\ge7$" is now checked through $k=13$, the last $b=k$ row of DFCD Table 3. I found no published effective tabulation for $k\ge14$.
7. **[proved]** *Claim 6 ($R_6\ge0.0044890959$ from Li–Shi $C(6,3,2)$).* **CONFIRMED.**
   - Li–Shi Eq. (11) with $s=3$, $d=2$, $r=2$ gives $\ell=4$ and $|C|=144$, matching the attempt's description.
   - Check G uses a different enumeration, a histogram of balanced simplex coordinates, with counts $[307881,194400,19440,9720,0]$. It gives exactly $P(\mathrm{sep})=2815/46656$ and rate $0.0044890959$.
   - Xing–Yuan Theorem 5.3 states $R_6\ge0.004488$. The new value exceeds $0.004489$, so it beats any value XY's figure can represent.
   - This is an evaluation of an existing code. It is a minor numerical lower bound, not a new construction.
8. **[heuristic]** *Claim 7 ($q=5$ searches).* **NOT RE-RUN.** I only reproduced the 152 separated sets and rate $0.014526644930591$ of the Xing–Yuan code with `evalcode.py`. The label "heuristic / numerical evidence" is appropriate.
9. **[heuristic]** *Novelty.* **MOSTLY CONFIRMED, WITH ONE CORRECTION.**
   - *Searches.* I searched the web, ran arXiv API searches ("k-hashing", "perfect hashing" sorted by date through 2026-12-09, zero-error list hash), and read the Li–Shi (Nov 2026) §1.1 survey of upper bounds. None shows an upper bound on $R_k$ for general (nonlinear) codes after DFCD 2022.
   - *No prior spherical method.* None uses spherical codes, KL, or a Euclidean or hyperbolic-polynomial embedding. Della Fiore–Dalai 2024/2025 treat linear codes only.
   - *Correction.* DFCD §5 (proof of their Theorem 3) already averages over $k-4$ random anchors drawn from $p$, combined with Hansel and a minimum Hamming-distance (Aaltonen) bound. They do this only near uniform frequencies and only qualitatively. The anchor averaging of Claim 2 is therefore not new in itself.
   - *What is new.* The all-distribution Euclidean embedding (the Hessian identity, Newton/Gårding, and the AM–GM identity) and its use with KL are new as far as I can find. That is the step DFCD could not make quantitatively.

## Details

**Crux (minimum vs average).** The brief's concern is a valid trap: KL needs **all** pairwise inner products at most $\cos\theta$. Here the mean-square condition concerns *norms*, not distances. Distances are controlled pair by pair by Claim 2.

The only averaged quantity is $\mathbb E\|V\|^2$. Markov plus the norm-equalizing lift converts it into a minimum-angle code, at a cost of a factor $1+2\eta/\mathrm{FK}$ in $1-s$. That factor is removed by $\eta\to0$, because rate is insensitive to the constant fraction $\eta/(A+\eta)$.

The averaging inside Claim 2, over anchors $z$ for a fixed pair, gives a lower bound on a *fixed-pair* quantity. It is legitimate because the inequality holds for every anchor tuple and is then averaged.

**Second-order remarks (not errors).**
- The lemma also requires $v(a)$ only for support symbols. That is all Claim 3 uses, because $x_i$ always lies in the support of $f_i$.
- The dimension bound $k-1$ per coordinate is generous: $|\mathrm{supp} f_i|-1$ suffices. A code with small supports would only get a better bound.
- KL's bound (2.6) is asymptotic for fixed $\theta$. It is applied with $s$ fixed before $n\to\infty$, which is correct.

**What the attempt should change, in place.**
1. Correct the DFCD values to 0.16894, 0.08475, 0.04090 and 0.01889 everywhere, with margins as in the table above.
2. Fix the k=4 row wording.
3. In the Novelty section, credit DFCD §5 for anchor averaging plus a minimum-distance bound in the balanced case.
4. Optionally, add the certified $k=13$ row and the corollary $\rho_k<\mathrm{FK}_k$ for all $k\ge4$.

I did not edit the attempt file; these are left to its author.

## Verification

`code/referee_spherical_checks.py` runs in about 10 s and prints `ALL REFEREE CHECKS PASSED`. It needs sympy 1.14, mpmath 1.3 and numpy 2.5, run in a private venv.

| check | what it does | result |
|---|---|---|
| A | Hansel-average weight vs. Hessian, exact | $k=4..8$ |
| B | Step-2 cost identity, exact | $k=4..7$ |
| C | AM–GM identity in termwise-nonnegative triple form, exact | $n=3..8$ |
| D | PSD of $\frac{m-1}{m}dd^\top-EH$, 40 digits, 420 points | $k=4..10$; min normalized eigenvalue $-7\cdot10^{-41}$, i.e. zero to working precision |
| E | Claim 2 and the assembled embedding on 17 actual perfect hash codes | $k=4,5$ |
| F | two-sided interval brackets for $\rho_k$ (256 bits) | $k=4..13$ |
| G | exact Li–Shi $q=6$ probability | — |

I also ran the attempt's own `certify_spherical_khash.py` (`ALL CERTIFIED`), `verify_embedding_lemma.py` and `lishi6.py`; all reproduce.

**Limits of these checks.**
- Checks A–C are symbolic only up to the stated $k$. For general $k$ the written proofs carry the argument, and I checked those by hand.
- Check D is numerical corroboration of a classical theorem.
- Check E is a sanity test, not a proof.

No Lean was run, as instructed. There is no frozen statement for this problem.

**Paper-worthiness (IEEE T-IT axes, my scores).**
- Correctness 5/5 on paper; it still needs the Lean gate before any manuscript.
- Novelty 4: a new embedding and spherical-LP route, and the first unconditional improvement on DFCD's $k=5,7,8$ values since 2022.
- Significance 3: gains of 0.2–1.6%, no $k=6$ improvement, and the order-$k^2$ gap untouched.
- Exposition 4.

Verdict: suitable as a Note (correspondence). It becomes a Full Paper only with more depth, for example combining the embedding with DFCD's prefix partition to beat $k=6$, a $(b,k)$ version, or a stability version that enables a balanced/unbalanced case split.

**Strongest case for rejection.** The numerical gains are small. Applying KL to Hansel-type distances is a natural step once Arikan, DGR and DFCD §5 had used Hamming-distance LP bounds. A referee could call the embedding lemma a clever but routine use of concavity of $e_m^{1/m}$.

## Dead ends

None of my own; this is a verification report. I looked for a counterexample to Claim 2 on short, locally minimal codes and found none (check E). I also tried to find any pair where the inequality is close to tight: the minimum slack ratio was 1.38.

## References

- Target: `2026-12-13-claude-opus-5-5-spherical-upper-bounds.md`. Also read: `2026-12-12-codex-new-r1-a.md`.
- S. Della Fiore, S. Costa, M. Dalai, "Improved bounds for $(b,k)$-hashing," IEEE Trans. Inf. Theory 68(8) (2022); arXiv:2012.00620v3: Table 1 (values with footnote markers), Table 3, §5 / Theorem 3.
- S. Della Fiore, S. Costa, M. Dalai, "New upper bounds for $(b,k)$-hashing," ISIT 2021; arXiv:2101.10916v1, Table II.
- V. Guruswami, A. Riazanov, arXiv:1805.04151v1, Theorem 1. S. Costa, M. Dalai, arXiv:2002.11025v1, Theorem 1.
- H. Cohn, Y. Zhao, arXiv:1212.5966, Eq. (2.6) (statement of the KL78 Theorem 4 bound).
- C. Xing, C. Yuan, arXiv:1908.08792, Theorem 5.3. S. Li, M. Shi, arXiv:2611.08230v1, §1.1 and Eq. (11).
- S. Della Fiore, M. Dalai, arXiv:2401.16288v3 and arXiv:2505.05239 (linear codes; no spherical methods).
- Code: `code/referee_spherical_checks.py`.
