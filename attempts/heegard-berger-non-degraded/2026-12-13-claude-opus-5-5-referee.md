---
problem: heegard-berger-non-degraded
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-12-claude-opus-5-5-less-noisy-sandwich.md` (commit `e9bd42bd`). The setting is the
fair BSC($p$)/BEC($e$) example with Hamming distortion.

- **Math.** Every `[proved]` claim (2, 3, 4, 5, 8) survives a line-by-line check. Claim 2 needs
  two cosmetic repairs: a reversed intermediate inequality and a wrong arXiv version label.
- **Numbers.** Independent code reproduces every figure. It was written from scratch and
  shares no code with the attempt: an HB *primal* LP over explicit schemes and a separately
  written minimax convex program.
- **Falsification.** On 30 random instances with $e>h(p)$, the new converse never exceeds
  an explicit HB scheme.
- **Strengthening.** The strict separation of Claim 5 also extends, with a two-line
  argument, to all small $D_1>0$.
- **Novelty.** Claim 3 is, as the attempt itself says (Claim 8), one feasible chain of
  Unal–Wagner's published LP (Thm. 4). The novelty is an explicit evaluation plus a
  two-decoder strict separation from the minimax bound. UW already gave strict LP-vs-minimax
  separations with $m\ge5$ decoders; the attempt does not mention this.
- **Paper-worthiness.** Not a paper by the IEEE T-IT bar, not even a Note as it stands.

No claim is refuted.

## Approach

1. **Sources.** Read AGENTS.md, the template, the problem file, both attempts in this
   directory and all of `code/`. Downloaded the primary sources and checked the cited
   theorem statements against the text.
2. **Proofs.** Re-derived each proof step: the model, the Csiszár-sum step, erasure
   interpolation, Jensen, the HB evaluation at $D_1=0$, and the minimax evaluation including
   coupling domination.
3. **Numerics.** Wrote independent numerics: `code/referee_tools.py`, `code/referee_check.py`
   and `code/referee_d1zero.py`, with logs `code/referee_check.log` and
   `code/referee_d1zero.log`.
   - The HB tool is a *primal* LP. Each feasible point is an explicit HB scheme: the folded
     common posterior plus private refinements. Its value is therefore an upper bound on
     $R_{\rm HB}$, and hence on $R$.
   - This is the opposite side from the attempt's dual computation. Agreement of the two
     brackets the true value.

## Claims

Numbering of the target attempt's claims is kept. Verdicts:

1. **[heuristic]** Claim 1 (`[heuristic]`, floating-point check of the codex file): **CONFIRMED**.
   - My minimax program at $\alpha=0$ gives $0.28304372$ at the benchmark.
     $\alpha=0.01,0.05,0.2$ give $0.28266,\ 0.28075,\ 0.26532$.
   - My primal HB upper bound is $0.2848549$. The certified HB value is $0.28485463$.
   - At $q=0.04$, $a(q)$, minimax and primal HB all agree to $10^{-8}$ ($0.34508071$).
   - These are floating-point agreements only.
2. **[proved]** Claim 2 (uniform-input less-noisy thresholds; TOW reading):
   **CONFIRMED-WITH-REPAIRS**.
   - (a) The BSC statement is correct ($e'\ge h(p)$, via MGL).
   - (b) The BEC second-order step is written with the inequality reversed. $g''(1/2)\ge0$
     is equivalent to $(1-2p)^2\le 1-e$, not $\ge$. The stated conclusion $e\le4p(1-p)$ is
     right.
   - (c) arXiv:1212.2396 has only a v1. The "June 7, 2021 DRAFT" header is a build date, so
     "arXiv v3" is wrong.
   - (d) "$R(D_1,0)=e$" needs the unstated condition $e\ge h(p)$.
   - The TOW reading itself is accurate: Def. 4, Lemma 5, Thm. 6 and Remark 2(ii).
3. **[proved]** Claim 3 (less-noisy sandwich converse): **CONFIRMED**. Every step checks; see
   Details. The bound is also an instance of [UW, Thm. 4] (Claim 8).
4. **[proved]** Claim 4 (closed forms at $D_1=0$, $e\ge h(p)$): **CONFIRMED**. HB closed form
   versus primal LP, and MM closed form versus a separately written minimax program: they
   agree to $\le2\times10^{-6}$ at 5 points.
5. **[proved]** Claim 5 (strict improvement at $D_1=0$): **CONFIRMED**.
   - The table is reproduced to 12 digits in 60-digit Decimal.
   - The intervals $[t_0,1/2]$ on which $\mathrm{MM}=h(p)$ are computed explicitly.
   - Strengthening: the separation persists for all $D_1\in[0,\delta)$; see Details.
6. **[heuristic]** Claim 6 (numerical map): **CONFIRMED as heuristic**.
   - All five excerpt rows at $e=0.6$ are reproduced: max-WZ, minimax and new to 5 digits,
     HB to within $3\times10^{-5}$ (my primal is an upper bound).
   - The count "18 of 25" is confirmed from all three logs.
7. **[heuristic]** Claim 7 (gaps in all regimes): **CONFIRMED as heuristic**, with a caveat.
   - At $(0.11,0.30)$, $(0.06,0.02)$: minimax $0.27994$, primal HB $0.28305$, max-WZ $0.22110$.
   - The attempt's own logs contain *negative* entries of HB − max WZ ($-0.00001$,
     $-0.00009$). These are impossible values. They show its dual/grid numerics carry errors
     of order $10^{-4}$, so gaps below about $10^{-3}$ in those tables are not evidence.
8. **[proved]** Claim 8 (placement inside UW's LP): **CONFIRMED**.
   - Checked against [UW, Thm. 4, Def. 3, Notation 8] (arXiv v1).
   - Novelty caveat: UW already prove that their LP strictly beats the minimax bound for
     odd-cycle index coding ($m\ge5$ decoders, Lemma 4). The attempt's "two-decoder"
     qualifier keeps its claim accurate, but the novelty section should say this.
9. **[proved]** (Referee addition.) For $h(p)<e<1$ and each $D_2<e/2$ there is $\delta>0$
   such that the new bound strictly exceeds the full minimax bound at every
   $(D_1,D_2)$ with $0\le D_1<\delta$.
10. **[heuristic]** (Falsification test.) On 30 random instances with $e>h(p)$, the optimized
    Claim-3 bound never exceeds an explicit HB scheme: $\max(\text{new}-\text{HB}_{\rm
    primal})=-3.5\times10^{-5}$. This is the expected direction; a positive value would have
    refuted Claim 3.

## Details

**Model check.**
- Decoder 1 has $Y_1=\mathrm{BSC}(p)$ and decoder 2 has $Y_2=\mathrm{BEC}(e)$. This matches
  the problem file.
- Non-degradedness holds iff $e>2p$, since BSC($p$) is a degraded BEC($e$) iff $e\le2p$.
- The attempt's "less noisy" is input-specific: $X\sim$ Bern(1/2) is fixed. This is
  *exactly* the notion in [UW, Def. 3] and [TOW, Def. 6], because there the auxiliary is
  coupled to the given source pmf.
- In the all-inputs sense, BSC($p$) is never less noisy than BEC($e$) for $e<1$. As
  $s\to0$, $(1-e)h(s)$ dominates $h(p\star s)-h(p)$. So the input restriction matters, and
  it is correctly used.

**Claim 2 (re-derived).**
- Let $f(s)=h(p\star s)-(1-e')h(s)$. Then $I(T;Y_1)-I(T;\mathrm{BEC}(e'))=f(\tfrac12)-\mathbb
  E f(Q_T)$, with $\mathbb EQ_T=\tfrac12$.
- If $f(s)>f(\tfrac12)$ for some $s$, put mass $\tfrac12$ at $s$ and at $1-s$. So LN holds
  iff $f\le f(\tfrac12)$ pointwise.
- MGL convexity gives $h(p\star s)\le h(p)+h(s)(1-h(p))$. Hence
  $\sup_s\frac{h(p\star s)-h(s)}{1-h(s)}=h(p)$, approached as $s\to0$.
- Numerically the supremum equals $h(p)$ to 9 digits for $p=0.05,0.11,0.2$. The ratio is
  $0/0$ at $s=\tfrac12$, with limit $4p(1-p)<h(p)$, so that endpoint must be excluded.
- The reverse-direction threshold computed by bisection equals $4p(1-p)$ to $2\times10^{-7}$.
- Admissible $W_{e',\zeta}$ require $e'h(\zeta)\ge h(p)$ (compare $s=0$ with $s=\tfrac12$),
  hence $e'\ge h(p)$. This holds on a grid spot-check.

**Claim 3 (line by line).**
- **Step 0** is an identity. $M=f(X^n)$ gives $I(X^n;M|A^n)=I(X^n;M)-I(M;A^n)$ for any
  $A^n$ produced from $X^n$ by a channel.
- **Step 1** is the standard WZ converse with $U_i=(M,Y_1^{-i})$, and convexity of
  $\mathrm{WZ}_1$.
- **Step 2.** Let $T_i=(M,Y_1^{i-1},W_{i+1}^n)$. The two cross terms of the Csiszár sum
  vanish because $(Y_1^{i-1},W_{i+1}^n)$ is independent of $(Y_{1i},W_i)$.
  $T_i-X_i-(Y_{1i},W_i)$ holds because the letter-$i$ noise is independent of everything
  else. $X_i$ is uniform. So each term is $\ge0$.
- **Step 3(a).** $W$ includes the erasure flag, consistent with the LN test in
  `ln_sandwich.py`.
  - So $I(M;W^n)-I(M;E'^n)=I(M;S_K|E'^n)$, with $K$ the erased set.
  - The chain rule gives a sum over $i\in K$ of $I(S_i;M,E'^{n},S_{K,<i})$. Here $S_i$ is
    independent of $(E'^{-i},S_{<i})$, and the erasure of $i$ is independent of everything.
  - Taking $\Pr(i\in K)=e'$ gives $\ge e'\sum_iI(S_i;M,E'^{-i})$. Correct.
- **Step 3(b).** By conditioning on the erasure status of letter $i$,
  $\partial_{\varepsilon_i}I(M;E^n)=-I(M;X_i|E^{-i})=-I(X_i;M,E^{-i})$.
  - Each such term is nonincreasing along the degrading path.
  - Integrating from $e'$ to $e$ gives $\ge(e-e')\sum_iI(X_i;M,Y_2^{-i})$. Correct.
- **Step 4.**
  - $e\,\delta_i\le$ decoder 2's error at letter $i$. Erasure is independent, and the estimate
    on an erasure is a function of $(M,Y_2^{-i})$.
  - The two Jensen steps use concavity of $h$ and of $h(\zeta\star\cdot)$, an affine map
    composed with $h$.
  - Monotonicity gives $\delta'_i\le\delta_i$.
  - Final Jensen: $1-h(x)$ and $1-h(\zeta\star x)$ are convex and nonincreasing on
    $[0,\tfrac12]$, and $\bar\delta\le t$. Correct.

**Claim 4.**
- **HB.** Under the LN of Claim 2, the HB rate equals
  $I(X;U,V_2|Y_2)+H(X|U,Y_1)=h(p)+\mathbb Eb(R)-\mathbb Ea(Q)$.
  - Jensen applies with $a$ convex, since $a=h(p)-H_s(X|Y_1)$.
  - $\breve g$ is convex, $\ge0$, and equals $0$ at $\tfrac12$, so it is nonincreasing.
  - Achievability is by flagged BSC mixtures with $V_1=X$.
- **Minimax.**
  - Minimizing over decoding maps is justified because both $L_1$ and $L_2$ decrease when an
    auxiliary is replaced by a function of itself.
  - $D_1=0$ forces $A$ to be the constant map $X$, so $L_1=h(p)$ and
    $L_2=\mathbb E[e(1+h(z)-h(z\star Q_B))]$.
- **Coupling domination.** $\alpha=0$ is the worst coupling.
  - On erasures, any coupling yields a binary channel with errors $t_0,t_1\le z=p/e$.
  - Solving the $2\times2$ system for a post-processing to BSC($z$) always gave a valid
    stochastic matrix: over $2\cdot10^5$ random $(z,t_0,t_1)$ the minimum entry was
    $1.9\times10^{-6}>0$ (`referee_d1zero.py`, Part C).
  - So $H(X|B,Z)$ is largest at $\alpha=0$, and the $\alpha=0$ value is the full minimax
    bound.

| $(p,e,t)$ | HB closed | HB primal | MM closed | MM cvx | new (opt.) |
|---|---|---|---|---|---|
| (0.11, 0.6, 1/30) | 0.591524 | 0.591524 | 0.573952 | 0.573952 | 0.586621 |
| (0.11, 0.6, 0.1) | 0.574571 | 0.574572 | 0.528818 | 0.528818 | 0.563009 |
| (0.11, 0.6, 0.2) | 0.549142 | 0.549144 | 0.499916 | 0.499916 | 0.535011 |
| (0.11, 0.6, 0.35) | 0.513410 | 0.513410 | 0.499916 | 0.499916 | 0.508600 |
| (0.11, 0.75, 0.25) | 0.565418 | 0.565418 | 0.520099 | 0.520099 | 0.558512 |

**Claim 5.**
- 60-digit Decimal (`referee_d1zero.log`) gives the following margins of new-simple over
  MM: $4.946045\times10^{-3}$, $2.783056\times10^{-2}$ and $2.701292\times10^{-2}$. These
  match the attempt.
- The point where $\mathrm{MM}(0,et)$ reaches $h(p)$:
  - $t_0=0.03703$ for $(0.11,0.52)$;
  - $t_0=0.15110$ for $(0.11,0.6)$;
  - $t_0=0.28903$ for $(0.11,0.75)$.

  So "nonempty interval" holds.
- The step $e\,h(p/e)<h(p)$ (strict concavity) is correct.

**Referee Claim 9 (proof).**
- Fix $D_2<e/2$, so Claim 5 gives $\mathrm{New}(0,D_2)>\mathrm{MM}(0,D_2)$.
- The minimax bound is nonincreasing in $D_1$, because its feasible set grows. So
  $\mathrm{MM}(D_1,D_2)\le\mathrm{MM}(0,D_2)$.
- $\mathrm{New}(D_1,D_2)=\mathrm{WZ}_1(D_1)+\Lambda(t)$, and $\mathrm{WZ}_1$ is continuous
  at $0$.
- Hence $\mathrm{New}(D_1,D_2)>\mathrm{MM}(D_1,D_2)$ for all small $D_1$. $\square$

So the strict two-decoder separation is proved on an open set relative to $D_1\ge0$, not only
on the edge.

**Claim 8.** [UW, Thm. 4] (arXiv v1, p. 7) uses two constraints:
- monotonicity, $K(A,C)\ge K(B,C)$ for $(B\succeq A|C)$;
- monotonicity$^+$, $K(A)\ge K(B)+R(D_A)$ for $A-B-X$, with $R(D_A)$ from Notation 8.

For the chain:
- With $A=Y_2$, $B=W$, the set $D_{Y_2}=\{D_2\}$, and $\min I(W;V|Y_2)$ evaluates exactly to
  $e'(1-h(\zeta\star t))+(e-e')(1-h(t))$. Only erased $Y_2$ letters contribute, split as
  $e'/e$ "BSC($\zeta$) branch" and $(e-e')/e$ "reveal branch". Jensen gives the bound, and
  $V=\mathrm{BSC}(t)(X)$ attains it.
- $K(W)\ge K(Y_1)$ is monotonicity with $C=\emptyset$.
- $K(Y_1)\ge\mathrm{WZ}_1(D_1)$ is monotonicity$^+$ to $X$.

The placement is correct.

## Verification

- Independent code, written from scratch, never imports `hb_tools.py`:
  - `code/referee_tools.py`: primal HB LP (HiGHS), minimax convex program (Clarabel), LN
    test, new bound.
  - `code/referee_check.py`: log `code/referee_check.log`, about 8 minutes.
  - `code/referee_d1zero.py`: log `code/referee_d1zero.log`, 60-digit Decimal.
- Floating point except Claim 5's closed forms (Decimal, correctly rounded `ln`). Nothing is
  interval-certified. The primal LP values are explicit schemes up to LP tolerance
  ($\sim10^{-9}$).
- No Lean (per instructions; the problem has `lean_status: pending`).

**Primary sources read (versions):**
- [UW] arXiv:1612.03459v1 (only version on arXiv): Defs. 3–5, Notation 8, Thms. 3–6, 11,
  Lemma 4, §V.B. Journal version IEEE T-IT 2019 (DOI 10.1109/TIT.2019.2922625) not read
  (paywalled). Theorem numbers there may differ, and the attempt cites only the preprint.
- [TOW] arXiv:1212.2396v1 (only version): Defs. 4, 6, Lemma 5, Thm. 6, Remark 2. Journal
  version IEEE T-IT 60(9):5516–5532, 2014, not read.
- Timo–Chan–Grant arXiv:0901.1705v2: no BSC/BEC two-decoder evaluation found by search.
- Benammar–Zaidi arXiv:1508.06434 (two sources, degraded reconstruction sets): different
  model. It states that HB is known optimal for degraded, reversely degraded, or
  conditionally less noisy side information. That last item is TOW's deterministic-distortion
  setting, consistent with Claim 2.
- Watanabe arXiv:1105.2864v2: product sources and complementary delivery for binary
  symmetric sources. Not this example.
- Not fetched, cited from memory of their scope only:
  - Heegard–Berger 1985 and Kaspi 1994 (degraded case);
  - Tian–Diggavi (side-information scalable coding; degraded/reversely degraded);
  - Benammar–Zaidi's common-reconstruction paper;
  - Ahmadi–Tandon–Simeone–Poor, common reconstruction (arXiv:1112.1762, seen in search only).

  None of these targets non-degraded lossy converses for this example.
- **Searches** (web, Dec 2026): "Heegard-Berger non-degraded converse BEC BSC" and
  "Heegard-Berger less noisy lossy outer bound 2023–2025". Neither found a converse beyond
  minimax for this example, nor a two-decoder LP-vs-minimax separation.

## Novelty and paper-worthiness (IEEE T-IT bar)

- **Correctness 5/5** on the proved claims, after the cosmetic repairs to Claim 2.
- **Novelty 2/5.** The converse is one hand-picked chain of UW's published LP; the attempt
  says so. The proof ingredients are textbook: Csiszár sum, BEC area derivative, MGL. What is
  new:
  - the explicit virtual $W$;
  - the closed forms at $D_1=0$;
  - a *two-decoder* example where UW's LP strictly beats the minimax bound. UW only exhibited
    $m\ge5$ examples, and left the two-decoder TOW case open in §V.B.
- **Significance 2/5.**
  - No new exact value of $R$.
  - The benchmark band ($4p(1-p)<e<h(p)$) is untouched and provably out of reach of this
    construction.
  - Interior gaps to HB remain about 0.005–0.02.
- **Exposition 3/5.**
- **Strongest case for rejection.** "Evaluate a known LP bound at a cleverly chosen auxiliary
  in one binary example" is an exercise-level corollary of [UW, Thm. 4]. It neither settles
  any rate nor gives a general theorem.
- **Verdict: no paper (neither Full nor Note) as it stands.** It would become Note-worthy if
  either of the following is achieved:
  - (i) $R(0,et)=h(p)+\breve g(t)$ is decided for $e>h(p)$, i.e. HB tightness or a strict
    gap on the lossless-at-stronger-decoder edge;
  - (ii) the sandwich is turned into a general two-decoder theorem characterizing when UW's
    LP strictly beats minimax.

## Dead ends

- I tried to find a counterexample to Claim 3 by looking for any instance where the
  optimized bound exceeds an explicit HB scheme. There were none in 30 random instances
  (Claim 10). The closest call was $-3.5\times10^{-5}$ at
  $(p,e,D_1,D_2)=(0.2014,0.7622,0,0.3711)$, which is near $t=\tfrac12$ where both sides tend
  to $h(p)$.
- My first Claim-2 check reported a supremum of 1.0. That was a $0/0$ cancellation at
  $s\to\tfrac12$, not a counterexample. It is fixed in `referee_check.py` by restricting to
  $s<0.45$, and the log's Claim-2 block was regenerated with the fixed code.

## References

- Target: `attempts/heegard-berger-non-degraded/2026-12-12-claude-opus-5-5-less-noisy-sandwich.md`
  (commit e9bd42bd). Also read: `2026-12-12-codex-new-r1-b.md`.
- S. Unal and A. B. Wagner, "LP bounds for rate-distortion with variable side information,"
  arXiv:1612.03459v1; IEEE Trans. Inf. Theory, 2019, doi:10.1109/TIT.2019.2922625.
- R. Timo, T. J. Oechtering and M. Wigger, "Source coding problems with conditionally less
  noisy side information," IEEE Trans. Inf. Theory 60(9):5516–5532, 2014; arXiv:1212.2396v1.
- R. Timo, T. Chan and A. Grant, "Rate distortion with side-information at many decoders,"
  IEEE Trans. Inf. Theory, 2011; arXiv:0901.1705v2.
- M. Benammar and A. Zaidi, "Rate-distortion function for a Heegard–Berger problem with two
  sources and degraded reconstruction sets," arXiv:1508.06434.
- S. Watanabe, "The rate-distortion function for product of two sources with side-information
  at decoders," IEEE Trans. Inf. Theory, 2013; arXiv:1105.2864v2.
- C. Heegard and T. Berger, "Rate distortion when side information may be absent," IEEE Trans.
  Inf. Theory, 1985 (not re-read).
