---
problem: burst-deletion-code-redundancy
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-perfect-burst-codes.md`, written without having seen how that attempt was produced.

- **Mathematics.** I found no mathematical error. I checked every proof in Claims 1–5 line by line and
  brute-forced them independently: perfectness and single-deletion correction for all $n\le20$ and all $a$,
  and Claims 1–3 for $b\le6$, $n\le16$. I also re-derived every Table 1 entry with $n\le8$ using a different
  exact algorithm.
- **Novelty.** The headline claim is weaker than the attempt suggests.
  - $L_a(n)$ is **exactly Levenshtein's 1967 code**, in the derivative form written down by Wang, Tang, Sima,
    Gabrys and Farnoud (arXiv:2210.11818, Eq. (6), Thm. 6). Their Theorem 6 proof is the same $\Delta$-ladder
    case analysis, done from the deletion side.
  - Claim 1, the burst-insertion ball size, is published (Sun–Xi–Ge 2023; Lan–Sun–Yu–Ge 2025, Thm. III.2).
  - So perfectness is a two-line pigeonhole corollary of two known facts. I could not find it stated explicitly
    anywhere, but it is remark-level, not a theorem.
- **Paper-worthiness.** Not paper-worthy as it stands.

## Approach

1. **Inputs read.** I read AGENTS.md, the template, the problem file, the prior attempt
   (`2026-12-12-codex-scheduled.md`), the target attempt and its `code/`.
2. **Primary sources.** I fetched the primary sources listed under References and grepped their full text for
   (a) the exact definition of Levenshtein's code, (b) Schoeny et al. Thm. 4, (c) the burst-insertion ball
   size, and (d) any statement that a 2-burst code is *perfect*.
3. **Independent computation.** I wrote my own checks. They share no code with the attempt and use different
   algorithms:
   - deletion-side partition checks instead of insertion-ball checks;
   - `networkx.max_weight_clique` instead of HiGHS or `mis.c`.

## Claims

1. **[proved]** *(Levenshtein's code.)* The attempt's syndrome $\sigma(x)=\sum_{i=1}^n i(x_i\oplus x_{i+1})$
   ($x_{n+1}=0$) is literally $\mathrm{VT}(\psi(x))$ of Wang–Tang–Sima–Gabrys–Farnoud, Eq. (6). There
   $\psi(x)_i=x_i\oplus x_{i+1}$ for $i<n$, $\psi(x)_n=x_n$, and $\mathrm{VT}(w)=\sum_i iw_i$. Their Theorem 6
   says that $\{x:\mathrm{VT}(\psi(x))\equiv a \bmod 2n\}$ corrects a burst of at most 2 deletions. They state,
   citing Levenshtein, that $\mathrm{VT}(\psi(x))\equiv-\mathrm{VT}^{(r)}(0x)\pmod{2n}$, where
   $\mathrm{VT}^{(r)}$ is the run-index sum of Levenshtein's original definition, their Eq. (4)–(5). Hence
   $L_a(n)=C_L(-a \bmod 2n,\,n)$, Levenshtein's code. I confirmed the identity exhaustively for $n\le14$.
2. **[proved]** *(Perfectness is an immediate corollary of known results.)* Two facts are known:
   - each class $C_L(a,n)$ meets each $I_2(y)$ in at most one word, because it corrects an exact 2-burst
     (Levenshtein; WTSGF Thm. 6);
   - $|I_2(y)|=2n$ for every $y\in\{0,1\}^{n-2}$ (Lan–Sun–Yu–Ge, Thm. III.2 with $t=1,q=2$, attributed there
     to Sun et al. for $t=1$).

   The $2n$ classes partition $\{0,1\}^n$, so every class meets every $I_2(y)$ exactly once. That is the
   perfectness of Claim 4. I found no explicit statement of it in the sources listed below.
3. **[proved]** *(Computational confirmations; exact integer arithmetic, code in `code/referee_*.py`.)*
   - Every class $L_a(n)$, $2\le n\le20$, is a perfect exact-2-burst code. Its deletion balls are disjoint and
     cover $\{0,1\}^{n-2}$.
   - Every class corrects one deletion.
   - Claims 1–3 hold for $b\le6$ and $m\le16-b$. Claim 1 also holds for $q=3$ with $b\le3$, $m\le5-b$.
   - Every code in `exact_tables_results.jsonl` is valid, and every perfect-mode code really is perfect.
   - Every stored colouring has $2^{b-1}(n-b+2)$ classes, each a perfect code.
   - Every Table 1 value $B_b(n)$ and $B_{\le b}(n)$ with $n\le8$ is reproduced by an independent exact
     algorithm. This includes $B_2(8)=20$, whose `mis.c` certificate was not logged.

## Details

### Per-claim verdicts on the target attempt

| Claim | Verdict | Novelty |
|---|---|---|
| 1 (ball size $2^{b-1}(m+2)$; $q$-ary $q^b+m(q-1)q^{b-1}$) | CONFIRMED | **Known.** It is $\delta_{q,b}(m,1)=q^{b-1}(1+(m+1)(q-1))$ of Lan–Sun–Yu–Ge, Thm. III.2 (arXiv:2504.20460), credited there to Sun et al. for one burst. The attempt's guess "probably known" is right; it should cite this. |
| 2 (uniform $\pi$-fibres of size $m+2$) | CONFIRMED | Not found in the sources read. Elementary, a direct consequence of Claim 1's canonical form. Minor. |
| 3 (two monotone chains) | CONFIRMED | Not found as stated. Elementary: it is the VT picture after XOR with $\tilde e$. Minor. |
| 4 (perfect + single deletion) | CONFIRMED-WITH-REPAIRS | The code is Levenshtein's. Single-deletion and $\le2$-burst correction are Levenshtein's theorem; the ladder proof is essentially WTSGF Thm. 6. Perfectness is a pigeonhole corollary (my Claim 2). **Repair:** attribute the code; downgrade perfectness to a remark or observation; drop "the explicit ladder proof" from the novelty list. |
| 5 ($\lim=1$ for $b=2$) | CONFIRMED | Known: Levenshtein's code plus Schoeny et al. Thm. 4. The attempt already says so. |
| 6 (Table 1) | CONFIRMED-WITH-REPAIRS | See below. |
| 7 (perfect codes / perfect syndromes, small $n$) | CONFIRMED | Exhibited objects verified independently. Not found in the literature. Chee–Li–Zhang (ISIT 2015) study perfect burst-deletion codes only for $t\in\{n-2,n-3\}$ and $(n,t)=(5,2)$. |
| 8 (no linear perfect syndromes, listed families) | CONFIRMED for the instances I re-ran | I re-ran $(n,b,L)=(5,3,4..7)$ and $(6,3,5)$ in the derivative domain with $\pi$: 0 found. Positive controls work: $(5,1,6,x)$ finds VT; $(5,2,5,z)$ finds 4 locators. I did not re-run $(6,3,6)$ or the other dead-end scripts. |
| 9 (constant $=b-1$ for all $b$) | correctly labelled `[conjectural]` | Open. The small-$n$ evidence is all for $n\le10$. |

### Claim 4, line-by-line check

I recomputed every derivative entry:

- **Interior insertion ($p<m$, $c_0=\bar y_p$).**
  - $z_{p-1}=s_{p-1}\oplus1$ is a flip of weight $p$.
  - $z_p+z_{p+1}=c_0\oplus y_p=1$, contributing $p+1+j$.
  - The tail $z_{i+2}=s_i$ holds including the last entry, since $x_{m+1}\oplus0=y_{m-1}=s_{m-1}$. Its
    weights shift by 2.

  This gives $\Delta=2K_p+1+j$.
- **End insertion ($p=m$).** The values are $0$, $2n-1$ and $2K_m+1+j$.
- **Ranges of $K$.**
  - On $B$, $K=R_p$ strictly decreases, with values in $[0,\mathrm{wt}(s)]$.
  - On $A$, $K=\mathrm{wt}(s)+\#\mathrm{zeros}(s_{[0,p)})$ strictly increases, with values in
    $[\mathrm{wt}+1,m]$.

  So $K$ is a bijection onto $[0,m]$, and $\Delta$ is a bijection onto $[0,2n-1]$.
- **Single deletion.** The values $0$, $1+R_p$ on $B$ and $2p+1+R_p$ on $A$ are distinct and at most
  $p+m+1\le 2n-1$.

All correct. The proof is valid. It is the insertion-side version of the five-case $\Delta$-versus-$w$
analysis in WTSGF Thm. 6.

### Claim 6, labelling repair

Claim 6 carries one `[proved]` tag but mixes two kinds of evidence:

- exact, independently certified entries;
- HiGHS-only optima, which rest on floating-point LP bounds.

AGENTS.md requires one tag per claim. Split it:

- **(6a) [proved]:** all lower bounds (exhibited codes, re-verified), and every upper bound with $n\le8$. I
  have now reproduced all of those independently. That includes $B_2(8)=20$ and $B_{\le2}(8)=17$, so the
  dagger on $B_2(8)$ no longer depends on an unlogged run.
- **(6b) numerical, solver-certified:** the $n\ge9$ upper bounds not daggered by `mis.c`, and the "perf"
  column where it is strictly below $B_b(n)$ ($b=2$, $n=8,9$).

Where perf $=B_b(n)$, the upper bound is implied by $B_b(n)$. I independently checked:

- the SWGY column, recomputed by hand from Schoeny et al. Thm. 4, for all rows;
- the $\max_a|L_a(n)|$ list $2,2,4,6,10,16,30,52,94,172,316,586$ for $n=3..14$, which matches my run.

### What a correct attribution would say

"$L_a(n)$ is Levenshtein's code [Levenshtein 1967], in the derivative form of [WTSGF]. Since every exact-2-burst
insertion ball has size $2n$ [Sun–Xi–Ge; Lan–Sun–Yu–Ge], each of the $2n$ classes is in fact a **perfect**
exact-2-burst code. We give a direct proof via the $\Delta$-ladder."

### Paper-worthiness

**Not paper-worthy.**

- The only $b=2$ statement not already in print is perfectness, which is a two-line corollary.
- Claims 2–3 are elementary reformulations.
- Claims 6–7 are small-$n$ computations, with exact coverage only up to $n\le10$.
- Scored on the T-IT axes: Novelty $\le2$, Significance $\le2$, which means archive.
- A note would need at least one of:
  - an explicit perfect or near-perfect construction for $b=3$ with redundancy $\log n+2+o(1)$, which is
    Claim 9 for $b=3$;
  - a proof that perfect exact-$b$ codes exist for infinitely many $n$, for some $b\ge3$.

## Verification

All scripts are in `attempts/burst-deletion-code-redundancy/code/`. Each is pure integer arithmetic.

| Script | Command | Output |
|---|---|---|
| `referee_perfect_b2.py` | `python3 referee_perfect_b2.py 2 20` | `perfect_exact2: True single_del_all_classes: True` for every $2\le n\le20$ (≈16 s total). |
| `referee_structure.py` | `python3 referee_structure.py 6 16` | Every check passes (17 s). |
| `referee_levenshtein_form.py` | `python3 referee_levenshtein_form.py` | The identity holds for $n\le14$. |
| `referee_tables.py` | `python3 referee_tables.py . 7`, plus `exact_opt(8,b,mode)` for $b=2,3,4$ and both modes, each under 120 s | invalid stored codes: 0; all 7 colourings perfect; independent optima equal Table 1 for every $n\le8$. |

- **`referee_perfect_b2.py`.**
  - Builds each class $L_a(n)$.
  - Counts, for every $y\in\{0,1\}^{n-2}$, how many codewords have $y$ in their 2-burst deletion ball. It
    requires every count to equal 1.
  - Separately checks that single-deletion balls are pairwise disjoint within each class.
  - Negative controls fail as expected: plain VT $\sum ix_i \bmod 2n$, and the derivative syndrome mod
    $2n-1$.
- **`referee_structure.py`.** Enumerates all representations $(p,c)$ of each ball element, with no
  canonical-form shortcut, and checks:
  - the ball size;
  - that the residue-indexed type is the same for all representations;
  - the fibre sizes $m+2$;
  - the exact $-b$ steps of $T_e$, ordered by the rightmost representation.
- **`referee_levenshtein_form.py`.** Checks $\sigma(x)\equiv-\mathrm{VT}^{(r)}(0x)\pmod{2n}$, and the worked
  example of arXiv:2210.11818 ($\mathrm{VT}^{(r)}(01110100)=16$).
- **`referee_tables.py`.** Re-checks every stored code and colouring from the deletion side. It computes exact
  optima with `networkx.max_weight_clique` on the complement of the confusion graph.

**Not established here:**

- the $n\ge9$ solver-only optima;
- the perf values 18 and 31;
- the dead-end scripts other than `deadend_general_linear_locator.py`;
- whether Levenshtein's 1967 paper or his 1991 "Perfect codes in the metric of deletions and insertions"
  already states perfectness. I could not access either.

## Dead ends

- **Literature search for an explicit perfectness statement.** I searched:
  - Chee–Li–Zhang (perfect burst-deletion spectrum, ISIT 2015);
  - Schoeny et al. (full text);
  - WTSGF (full text);
  - Sun–Ge arXiv:2506.07609 (full text);
  - Lan–Sun–Yu–Ge arXiv:2504.20460 (full text);
  - arXiv:2506.07817 (fixed-length-burst Levenshtein ball);
  - web searches for "Levenshtein code" together with "perfect" and burst.

  None states that Levenshtein's code is perfect. The obstruction to settling priority is access to
  Levenshtein (1967) and Levenshtein (1991). No legitimate copy was found.
- **The Cheng–Swart–Ferreira–Abdel-Ghaffar copy on CORE.** It returned an HTML page, not the PDF, so I did not
  read it.

## References

- Target: `attempts/burst-deletion-code-redundancy/2026-12-13-claude-opus-5-5-perfect-burst-codes.md`. Prior
  attempt: `2026-12-12-codex-scheduled.md`. I read it, but its marker construction is not re-refereed here.
- V. I. Levenshtein, "Asymptotically optimum binary code with correction for losses of one or two adjacent
  bits," *Problemy Kibernetiki* 19, 1967; Engl. transl. *Systems Theory Research* 19, 1970. **Not accessed.**
  Its content is known to me only through WTSGF and Schoeny et al.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys, E. Yaakobi, "Codes correcting a burst of deletions or insertions,"
  IEEE Trans. Inf. Theory 63(4), 2017; arXiv:1602.06820. Full text read.
  - Thm. 4: $|C|\le(2^{n-b+1}-2^b)/(n-2b+1)$.
  - Sec. VI: Levenshtein's $C_L(n)$ has redundancy at most $1+\log n$. The code is not defined there.
- S. Wang, Y. Tang, J. Sima, R. Gabrys, F. Farnoud, "Non-binary codes for correcting a burst of at most $t$
  deletions," arXiv:2210.11818. Full text read: Sec. III-A–B, Thm. 5 (run-index form), Eq. (6) and Thm. 6
  (derivative form, proof by $\Delta$ cases).
- Z. Lan, Y. Sun, W. Yu, G. Ge, "Sequence reconstruction under channels with multiple bursts of insertions or
  deletions," arXiv:2504.20460v1 (Apr. 2025). Full text read, Thm. III.2. It credits the $t=1$ ball size to
  Y. Sun, Y. Xi, G. Ge (IEEE Trans. Inf. Theory 69(7), 2023), which I did not read directly.
- Y. Sun, G. Ge, "Correcting errors through partitioning and burst-deletion correction," arXiv:2506.07609.
  Full text read. It attributes the differential-VT code for $\le2$ bursts to Levenshtein.
- Y. M. Chee, Y. Li, X. Zhang, "Spectrum of sizes for perfect burst deletion-correcting codes," Proc. IEEE ISIT
  2015, pp. 1931–1935. Author copy read. It covers perfect BDCCs only for small, special parameters, and says
  nothing about Levenshtein's code being perfect.
- Z. Ye, G. Ge, "Substring edit correcting codes and optimal single burst-deletion correcting codes,"
  arXiv:2610.05696v1, 5 Oct. 2026. Abstract read: $\log n+O_{q,t}(1)$ for at most $t$ burst deletions, with
  the constant not explicit. The stated problem is settled, as the problem file says.
- arXiv:2506.07817, "On the fixed-length-burst Levenshtein ball with unit radius." Grepped only. It restates
  the burst-insertion ball size from Lan et al.
