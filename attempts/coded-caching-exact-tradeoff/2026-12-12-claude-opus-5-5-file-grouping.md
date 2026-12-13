---
problem: coded-caching-exact-tradeoff
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove a file-grouping reduction for arbitrary zero-error codes:
$R^*(N,K,M)\le R^*(cN,K,cM)$ for every integer $c\ge1$. It follows that the set of $N$ at
which a Maddah-Ali–Niesen (MAN) corner $(N,K,t)$ is settled is closed under multiplication.
Combined with the existing six-user $t=2$ certificates (6, 8 and 9 files), this settles
$R^*(12,6,4)=R^*(18,6,6)=4/3$. These are two of the four $K=6$, $t=2$ corners still listed
as open; only $N\in\{11,15\}$ remain. Everything is formalised in Lean as
`InfoTheory.PaperProofs.CachingFileGrouping`, against the frozen definitions and with no
linearity assumption. It builds, passes `leanchecker`, and uses standard axioms only. An
exhaustive orbit screen of two-demand Shannon LPs at $(7,7,2)$ found no pair reaching
$5/3$.

## Approach

The open $K=6$, $t=2$ list in the problem file is $N\in\{11,12,15,18\}$. The settled ones
include $N=6,9$, and $12=2\cdot6$, $18=2\cdot9=3\cdot6$. A code for many small files can be
read as a code for fewer, larger files: concatenate $c$ small files into one big file and
answer one big-file demand with $c$ small-file deliveries. This costs nothing in rate and
divides memory by $c$. It turns any converse at $N$ into a converse at $cN$ and avoids the
LP at $n=N+K+|\mathcal D|\ge 21$ variables, which the existing code cannot handle.

For the infinite open family $(N,7,2)$, YMA (2019) Theorem 4 never applies. There the
reduction means one exact $(N_0,7,2)$ corner would settle the infinite family
$(cN_0,7,2)$. So I also ran a structured, exhaustive two-demand screen at the smallest case,
$(7,7,2)$.

## Claims

1. **[proved]** (File grouping; Lean `group_achievable`, `optimalRate_group_le`.) For all
   $N,K$, all integers $c\ge1$ and all $M\ge0$: if $(M,R)$ is achievable for $(cN,K)$ in the
   sense of `IsCodedCachingAchievable`, then $(M/c,R)$ is achievable for $(N,K)$. Hence
   $$R^*(N,K,M/c)\le R^*(cN,K,M),\qquad\text{equivalently}\qquad R^*(N,K,M)\le R^*(cN,K,cM).$$
   Any supporting line $R+aM\ge b$ valid at $(N,K)$ gives $R+\tfrac{a}{c}M\ge b$ at $(cN,K)$.
2. **[proved]** (Corner transfer; Lean `corner_transfer`.) Suppose
   $R^*(N,K,tN/K)=\frac{K-t}{t+1}$, the rate is achievable at $(cN,K,tcN/K)$, and $c\ge1$.
   Then $R^*(cN,K,tcN/K)=\frac{K-t}{t+1}$. MAN achieves this rate for every $N$, though MAN
   achievability is formalised only for $K=6$, $t=2$ and for $t=1$. So the set
   $\{N\ge K:\ (N,K,t)\text{ instance of the Statement holds}\}$ is closed under
   $N\mapsto cN$. Conversely, a coded scheme beating MAN at $(cN,K,t)$ would beat MAN at
   $(N,K,t)$. A counterexample to the Statement therefore descends to divisors, and a search
   for one need only consider $N$ with no divisor $N'\ge K$ at which the corner is settled.
3. **[proved]** (New instances; Lean `six_mul`, `eight_mul`, `nine_mul`, `twelve_files`,
   `eighteen_files`.) For every integer $c\ge1$:
   $$R^*(6c,6,2c)=R^*(8c,6,8c/3)=R^*(9c,6,3c)=\tfrac43.$$
   In particular $R^*(12,6,4)=R^*(18,6,6)=4/3$. These are the $(12,6,2)$ and $(18,6,2)$
   instances of the frozen Statement, stated in Lean in its exact normalization. The open
   list for $K=6$, $t=2$ shrinks from $\{11,12,15,18\}$ to $\{11,15\}$. Neither 11 nor 15 has
   a divisor $\ge6$ other than itself, so Claim 2 cannot reach them.
4. **[proved]** (Bookkeeping; no other open corner is reached.) Divisor closure gives
   nothing new for the other open families listed in the problem file:
   - $t=1$, every $K\ge6$: for each such $K$ the settled file counts form an up-set
     $\{N\ge N_K\}$, e.g. $N_6=9$, $N_7=12$, $N_8=16$, $N_9=21$. For $K\ge10$ the up-set comes
     from the analytic threshold together with YMA Theorem 2. Every open $N$ is $<N_K$, so it
     is not a multiple of a settled $N_0\ge N_K$. For example $18=2\cdot9$ is open at $K=9$,
     but $9$ is open too.
   - $(9,7,3)$ and $(5,5,1)$: neither $N$ has a proper divisor $\ge K$.
   - $(N,7,2)$: nothing is settled yet.

   An exact certificate at any $(N_0,7,2)$ would now settle every $(cN_0,7,2)$.
5. **[heuristic]** (Numerical screen, floating-point HiGHS.) At $(N,K,t)=(7,7,2)$, $M=2$,
   fix the first demand as $1123456$. Take the second demand over all 416 orbits, under the
   240-element stabiliser of the first demand, of demands with exactly 5 distinct files
   (the minimum allowed by Claim 3 of `2026-12-07-claude-opus-5-5-t2-corner-6-6.md`) in
   which users 1 and 2 request a common file. No pair reaches the MAN rate $5/3$. The best is
   $1.655353$, at $1112347$; next is $1.655004$, at $1112357$. Of the 1979 orbits without
   the users-1-and-2 restriction, the first 37 (in sorted order) were also screened, with the
   same maximum. So no two-demand Shannon LP with this first demand and this second-demand
   type settles $(7,7,2)$.

## Details

### Claim 1 (file grouping)

Take a zero-error $(cN,K)$ code with file size $F$, cache alphabet size $C$, broadcast
alphabet size $B$, and maps `place`, `deliver`, `dec`. Index the small files by pairs
$(j,i)\in[N]\times[c]$ (Lean: `finProdFinEquiv : Fin N × Fin c ≃ Fin (N*c)`). Index the bits
of a big file of $cF$ bits by $(i,b)\in[c]\times[F]$. Big file $j$ is the concatenation of
small files $(j,1),\dots,(j,c)$. The new $(N,K)$ code is:

- **Placement:** user $k$ stores `place k` of the small-file library. Cache alphabet: $C$.
  The cache bound is
  $\log_2 C\le(M+\varepsilon)F\le(M/c+\varepsilon)\,cF$.
- **Delivery for big demand $d$:** for each $i\in[c]$, send `deliver` of the small-file
  demand $d^{(i)}_k=(d_k,i)$. The broadcast alphabet is $B^c$ (`finFunctionFinEquiv`), and
  $\log_2 B^c=c\log_2B\le(R+\varepsilon)\,cF$.
- **Decoding:** bit $(i,b)$ of big file $d_k$ is bit $b$ of
  `dec k d^{(i)} (cache) (i-th broadcast)` $=$ small file $(d_k,i)$. This is exact by the
  zero-error property of the original code.

The same $\varepsilon$ works for both budgets because $c\ge1$. Passing to infima uses that
the rate set at $(cN,K,M)$ is nonempty (rate $cN$ is always achievable; Known certificate
`rateSet_nonempty`) and that every rate set is bounded below by 0.

### Claim 3

Let $(M,R)$ be achievable at $(6c,6)$. Claim 1 gives $(M/c,R)$ achievable at $(6,6)$. The
six-file supporting line $R+\tfrac34M\ge\tfrac{17}{6}$
(`2026-12-07-claude-opus-5-5-t2-corner-6-6.md`; Lean `CachingSixConverse.converse_six`)
yields $R+\tfrac{3}{4c}M\ge\tfrac{17}6$. At $M=2c$ this is $R\ge 4/3$. MAN achievability at
$(N,6,N/3)$ for every $N$ (Lean `CachingSixAchievable.man_achievable`) gives the matching
upper bound. The $8c$ and $9c$ families use the lines of `2026-12-11-codex-three.md`
(`converse_eight`, `converse_nine`) in the same way. $(12,6,2)$ comes from $c=2$ on six
files, and $(18,6,2)$ from $c=3$ on six files (or $c=2$ on nine).

### Claim 4

The status of the corners is taken from the problem file's "Open cases (as of 2026-12-11)"
and from the attempts cited there. For each listed open $(N,K,t)$ I checked whether some
proper divisor $N'\ge K$ of $N$ is settled. Only $12=2\cdot6$ and $18=3\cdot6=2\cdot9$
qualify.

### Claim 5

`code/file-grouping/pair_orbits.py` computes the stabiliser of $d_1$ as all
$(\pi,\sigma)\in S_N\times S_K$ with $(\pi,\sigma)d_1=d_1$. It enumerates every
$d_2\in[N]^K$ with the prescribed number of distinct entries, keeps one representative
(the lexicographic minimum) per orbit, and solves the `PartialSymmetryLP` of
`code/t2-multidemand/find_t2.py` for $\mathcal D=\{d_1,d_2\}$ at $M=tN/K$. Each LP has
16 random variables and takes about 4 s. Full output:
`code/file-grouping/logs/pairs_7_7_2_Ne5_same12.log`, 416 lines, minimum $1.579201$ at
$2223456$. Because the restriction to users 1, 2 sharing a file and the use of a single
first demand are choices, the screen does not show that two-demand LPs cannot work at
$(7,7,2)$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/CachingFileGrouping.lean`:
  - `lake build InfoTheory.PaperProofs.CachingFileGrouping` succeeds with no warnings in the
    new file. It also rebuilt the imported `CachingSixConverse` chain.
  - `lake env leanchecker InfoTheory.PaperProofs.CachingFileGrouping` exits 0.
  - The file ends with a `run_cmd` guard. The guard fails if any of
    `group_achievable, optimalRate_group_le, corner_transfer, six_mul, eight_mul, nine_mul,
    twelve_files, eighteen_files` depends on an axiom other than `propext`,
    `Classical.choice` or `Quot.sound`.
  - The theorems are about the frozen `IsCodedCachingAchievable` and
    `codedCachingOptimalRate`. `twelve_files` and `eighteen_files` are stated in the exact
    form of the Statement's conclusion,
    `codedCachingOptimalRate N 6 ((2:ℕ)*(N:ℝ)/(6:ℕ)) = ((6-2:ℕ):ℝ)/((2+1:ℕ):ℝ)`.
  - The new theorems rest on the existing (unrefereed but Lean-checked) six-, eight- and
    nine-file supporting lines.
- **Numerics.** The Claim 5 screen is reproducible:

  ```
  cd attempts/coded-caching-exact-tradeoff/code/file-grouping
  python3 pair_orbits.py 7 7 2 1123456 5 --same12   # log: logs/pairs_7_7_2_Ne5_same12.log
  python3 pair_orbits.py 7 7 2 1123456 5            # partial: logs/pairs_7_7_2_Ne5.log
  ```

  It uses the `PartialSymmetryLP` of `code/t2-multidemand/find_t2.py`, with SciPy HiGHS IPM.
- No independent review yet.

## Dead ends

- **Fractional grouping does not reach $N=11,15$.** I tried to map $N'$ files onto
  $N\nmid N'$ big files using $b$ parallel copies of the library, with big file $j$ owning
  $n_{jq}$ small files in copy $q$. The construction gives
  $R^*(N,K,MN/N')\le\frac{\lceil N'/N\rceil N}{N'}R^*(N',K,M)$. The factor is $>1$ unless
  $N\mid N'$, so the corner value is lost. A transfer to $11$ or $15$ files would need a
  different reduction, e.g. adding files, and adding files goes the wrong way for a
  converse.
- **Direct LP at $(11,6,2)$ and $(15,6,2)$.** I did not attempt these. Covering all files
  needs at least three or four demands, and the pattern of `2026-12-11-codex-three.md`
  suggests this matters. That gives $n\ge 21$ variables, i.e. about $10^8$ elemental rows
  before reduction, beyond the memory of the current dense-mask builder in
  `code/man-corner-lp/caching_lp.py`. A chunked, deduplicating builder would be needed.
- **Two-demand LPs at $(7,7,2)$ (Claim 5).** This was the analogue, one user up, of the
  pairs that settle $(6,6,2)$ and $(8,6,2)$. It fails across the whole structured class;
  the gap is at least $0.011$. Likely next steps are triples, e.g. the best pair plus a
  third demand chosen by an orbit screen, or the first demand $1112345$ with $N_e=5$. A
  triple LP has 17 variables and is still cheap (about 10 s).

## References

- Prior attempts read: `2026-11-30-claude-opus-5-5-man-corner-lp.md`,
  `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-caching.md`,
  `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md`,
  `2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`, `2026-12-06-codex-analytic-t1-audit.md`,
  `2026-12-07-claude-opus-5-5-t2-corner-6-6.md`, `2026-12-11-codex-three.md`.
- Lean used: `InfoTheory.PaperProofs.CachingSixConverse` and `CachingSixAchievable`
  (six-user lines and MAN scheme); `Known/Certificates/CodedCachingExactTradeoff.lean`
  (`rateSet_nonempty`, `rateSet_bddBelow`, `log2_pow'`).
- M. A. Maddah-Ali, U. Niesen, "Fundamental limits of caching," IEEE T-IT 60(5), 2014.
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, "Characterizing the rate-memory tradeoff in
  cache networks within a factor of 2," IEEE T-IT 65(1), 2019 (arXiv:1702.04563).
- C. Tian, "Symmetry, outer bounds, and code constructions: a computer-aided investigation
  on the fundamental limits of caching," Entropy 20(8):603, 2018.

**Novelty check.** The grouping argument in Claim 1 is elementary, and it is the standard
"split a file into subfiles" idea run in reverse. I expect it to be folklore. I did not find
it stated as a lemma in the sources above (as read for the earlier attempts) or in a web
search for file-count scaling and concatenation converses for coded caching. That search
returned Lim–Wang–Gastpar arXiv:1601.05690, arXiv:1702.04834, Ghasemi–Ramamoorthy
arXiv:1501.06003, arXiv:1501.02549 and arXiv:1912.01082, none of which shows it in the
abstract or snippet. I claim no novelty for Claim 1 itself. What I claim as new relative to
this problem's record and the cited literature is its use: the $(12,6,2)$ and $(18,6,2)$
corners, the infinite families of Claim 3, the descent of counterexamples, and the Lean
formalisation against the frozen definitions. At $N=12,18$, YMA Theorems 2 and 4 stay below
$4/3$ (`code/man-corner-lp/known_converses.py`). Brembilla et al. (arXiv:2511.19639) treat
linear codes and small $N$ only.
