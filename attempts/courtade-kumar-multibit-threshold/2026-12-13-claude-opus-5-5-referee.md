---
problem: courtade-kumar-multibit-threshold
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (partial-result, unverified).

| # | Target claim | Verdict |
|---|---|---|
| 1 | Single-cell stability: if $\lvert a/b-1\rvert\le K^{-14}$ then $D_p(A)\ge h\,(ka+K^{-14}d(A))$, for $L=\ln(1/p)\ge K^{16}$, $K=1000k$, all $n\ge k$ | **CONFIRMED** (cosmetic constant repairs only, see R1–R2) |
| 2 | Partition bound $k(\ln2-h)-I(f(X);Y)\ge hK^{-14}\sum_j d(A_j)$, equality exactly for codimension-$k$ subcube tilings, failure needs $k>L^{1/16}/1000$ | **CONFIRMED** |
| — | Corollary: for each fixed $k$, no counterexample exists at $p\le\exp(-(1000k)^{16})$, for any $n$. So a $k\ge7$ counterexample cannot be pushed to $p\to0$ by increasing $n$ | **CONFIRMED** (as a corollary of Claim 2) |
| — | 15,096 finite checks (14,746 non-subcube cells plus 350 single swaps) | **CONFIRMED** (re-run, same counts, 0.64 s) |
| — | Critique of the earlier fixed-$n$ low-noise argument ([gemini-b1](2026-12-12-gemini-b1.md) Claim 5): its cutoff $p_0(n,k)$ depends on $n$ | **CONFIRMED** |

I re-derived every step of the hand proof. Hidden $n$-dependence was the main risk, and I found none. Every analytic tool is dimension-free: the crossing/energy bookkeeping, a Bessel bound for $\Delta_iP_t$, Bonami–Beckner hypercontractivity, the slice-norm factor $2^{|J|(1/2-1/q)}$ with $|J|\le k$, and Cauchy–Schwarz over coordinates. An independent float64 checker also passed. It covered 825 adversarial (family, $n\le10$, $p$) cases, all 36,296 non-subcube cells of mass $2^{-k}$ on $n=5$ for $k\in\{3,4\}$, and 1,440 tail-symmetric quantizers with tail length up to 400. It also checked three lemma-level inequalities, and it found no violation and no degradation with $n$.

**Paper-worthiness.** The proof is correct, but the cutoff $p\le\exp(-(1000k)^{16})$ is astronomically small, the threshold $k^*$ is untouched, and all known counterexamples live at high noise. My scores are Correctness 3 (pending Lean), Novelty 3, Significance 2 and Exposition 2. **Recommendation: do not draft a standalone manuscript.** Keep it as a strong partial-result attempt. The Note route section below says what would change this.

## Approach

1. I read the problem file (bits, $f:\{-1,1\}^n\to\{-1,1\}^k$, BSC($p$), benchmark $k(1-h_2(p))$, $k^*=\min\{k\ge2:\text{dictators fail}\}$). I also read the frozen Lean file `lean/InfoTheory/Problems/CourtadeKumar.lean` (read only). It has Boolean codomain `(Fin n → Bool) → Bool`, so it covers only $k=1$. No multibit statement exists (`lean_status: pending`), and the target correctly claims no formal result. I read both earlier attempts and the target's code.
2. I audited the proof line by line, re-deriving each inequality and constant (see Details). The target works in nats. That is equivalent to the bits formulation: the target's $k(\ln2-h)$ is $k(1-h_2(p))\ln2$.
3. I re-ran the target's script and wrote an independent checker, [code/referee_check.py](code/referee_check.py).
4. For the literature check I read the primary sources listed under References.

## Claims

1. **[proved]** (Audit result, checked by re-derivation.) Claims 1 and 2 of the target hold as stated, under $n\ge k\ge1$ and $L\ge K^{16}$. Every constant in the proof is independent of $n$. The only repairs needed are bookkeeping constants R1 and R2, and both are absorbed by the existing slack.
2. **[proved]** (Reference.) The edge case $k=n-1$ is already known for **all** $p$: Huleihel–Ordentlich (ISIT 2017), as cited by Mahdavifar–Beirami. The edge case $k=n$ is trivial: equality holds iff $f$ is a bijection, i.e. a tiling by points. For $k=1$ the target's inequality is implied by the 2026 all-$p$ proofs, so only the stability term is extra there.
3. **[heuristic]** (Numerical, float64, not interval-certified.) No tested non-tiling quantizer beats dictators. The tests are 825 evaluations ($n\le10$, $p\in\{10^{-2},10^{-4},10^{-8}\}$) and 1,440 tail-symmetric evaluations ($n$ up to 403, $p\in\{10^{-3},10^{-6}\}$). The empirical stability constant $\min (\text{gap}/h)/\sum_j d(A_j)$ is about $0.62$ on the $n\le10$ families, so the proved constant $K^{-14}$ is very pessimistic.
4. **[proved]** (Literature, to the extent of the sources below.) None of the sources I read states a uniform-in-$n$ low-noise optimality result for $k\ge2$. Mahdavifar–Beirami v2 states the whole range $2\le k\le7$ only as Conjecture 13. Chandar–Tchamkerten's note has no $p\to0$ result.

## Details

Notation follows the target. $F=1_A$, $a=\mathbb E F$, $b=2^{-k}$, $D_p(A)=\operatorname{Ent}(F)-\operatorname{Ent}(P_\tau F)$, and $\mathcal E(u,v)=\tfrac14\sum_i\mathbb E[\Delta_iu\,\Delta_iv]$.

### Setup (verified)
- By reversibility, $P_\tau 1_{A_j}(y)=\Pr(f(X)=j\mid Y=y)$, so $H(f\mid Y)=\sum_j D_p(A_j)$ and $I=H(f)-\sum_jD_p(A_j)$.
- For a codimension-$k$ subcube, $D_p=kah$. This gives the benchmark and the equality case, including non-decision-tree tilings. I checked the $n=4$, $k=3$ eight-edge tiling numerically and got gap $0$.
- The generator of $P_t$ is $\tfrac12\sum_i\Delta_i$, and $-\partial_t\operatorname{Ent}(P_tu)=\mathcal E(P_tu,\ln P_tu)$. Both are correct.

### Common edge estimate, (1)–(2) (verified)
- $\lVert Mg-g\rVert_\infty\le 1-(1-p)^j\le kp\le\eta=pL^8$.
- A crossing edge has $\Delta u\ge1-4\eta$ and $\Delta\ln u\ge\ln\frac{1-2\eta}{2\eta}$. With $\Pr_x(\text{cross along }i)=2B_i$ this gives $\tfrac12 Bc\le R/\tau$.
- Then (1) follows from $\tau\ge2p$, $h\le p(L+1)$ and $(L+1)/(L-8\ln L-O(1))\le1+K^{-14}$, which holds for $L\ge K^{16}$.
- The normalization of $B$ is correct: a codimension-$k$ subcube has $B=ka$, i.e. edge boundary over $2^n$.
- (2): the function $x\ln x-x^2/2$ is convex on $[0,1]$, so Jensen gives $\operatorname{Ent}(v)-\operatorname{Ent}(P_sv)\ge\tfrac12(\lVert v\rVert^2-\lVert P_sv\rVert^2)$.
- In Walsh coordinates the head multipliers are at least $(1-2p)^{2k}\ge1/2$, and $\lVert F\rVert^2-\lVert g\rVert^2=\mathbb E g(1-g)$. Together these give $\sum\mathbb Eg(1-g)\le4R$.
- $\mathbb E\lvert F-g\rvert=2(a-\lVert P_{s/2}F\rVert^2)\le2\mathbb Eg(1-g)$, and $\lvert G-g\rvert\le2g(1-g)$. So $\sum\mathbb E\lvert G-F\rvert\le16R$, sharper than the stated $40R$.
- Third bound: $g(1-g)\ge\eta/2$ on the intermediate set, so $\Pr\le8R/\eta\le16KmL^{-7}$.
- Energy: $(\Delta u)^2\le\Delta u\,\Delta\ln u$ on $(0,1]$. Removing $M$ costs at most a factor $2$ and clipping at most $(1-2\eta)^{-2}$, giving $\le4KmL$. All of this is dimension-free.

### Recovering entropy from crossings, (3)–(4) (verified)
- (4) holds: $\mathcal E(P_tV,\psi)=\mathcal E(G',P_t\psi)$, by self-adjointness and because constants are killed.
- Bound on a crossing edge, step 1: $P_tV(x)=\tfrac{1+r}2A+\tfrac{1-r}2B$ gives $\lvert\Delta_i\ln P_tV\rvert\le\ell(r)$.
- Step 2: $\Delta_iP_t\psi=r\,P_t^{(-i)}[\Delta_i\psi]$ supplies the factor $r$.
- Step 3: $\int_0^\infty r\ell(r)\,dt=\int_0^1\ell=2\ln2$, so the coefficient is exactly $\ln2$ per unit of $B$. This is tight for subcubes. In effect it is a semigroup proof of Harper's inequality $B\ge a\log_2(1/a)$.
- Bessel bound: the functions $\phi_i=(x_iZ_i-r)/\sqrt{1-r^2}$ are orthonormal, and $\mathbb E[v\phi_i]=\sqrt{1-r^2}\,\Delta_iP_tv/(2r)$. I recomputed this. The bound $\sum_i\lvert\Delta_iP_tv\rvert^2\le\frac{4r^2}{1-r^2}\lVert v\rVert_\infty^2$ is the crux of dimension-freeness. It is correct, and the checker confirms it (max ratio $0.67$ in the final run).
- Non-crossing edges: Cauchy–Schwarz and $\int r/\sqrt{1-r^2}\,dt=\pi/2$ give $\pi\cdot8K^2mL^{-3}\le32K^2mL^{-3}$.

### Forcing $|J|\ge k$ (verified)
- $\mathbb E\operatorname{Var}(F\mid X_J)\ge a-2^{|J|}a^2\approx a/2$ for $|J|\le k-1$. Passing to $G$ costs at most $4\sum\mathbb E\lvert G-F\rvert$.
- The variance-as-integral identity is correct.
- Crossing edges with small $B_i$ after time $1/K$ are handled as follows. Bonami–Beckner from 2 to $q=1+e^{2z}$ applies on each $J$-slice. The slice-norm factor is $\le2^{|J|(1/2-1/q)}\le2$. Then $\sum_{i\in U}\lVert\Delta_iP_{t-z}G\rVert_2^2\le4K e^{-2(t-2z)}\mathbb EG^2$, using $de^{-d/K}\le K$. Hölder with exponent $1/2-1/q\ge1/(5K)$ finishes it. The total is $\ll a/100$, and (6) follows with margin ($\ge0.77a$).
- Section means lie in $[a/K,3a]$. Hypercontractivity goes $1+1/K\to2$ at correlation $K^{-1/2}$, then the centered part is contracted by $rK^{1/2}\sqrt{Q-1}\le2K^{-3}$, then hypercontractivity goes $2\to Q$. These give $\lVert P_tV_\pm-\mathbb EV_\pm\rVert_Q\le8K^{-3}a$, and Markov gives a bad-set probability $\le e^{-2K^3}$.
- On the good set the ratio $\rho\le(8K-1)/(8K+1)$, and convexity of $\ell$ ($\ell(\lambda x)\le\lambda\ell(x)$) gives the factor $1-1/(4K)$.
- The averaging step is valid because the outer kernel preserves uniform measure and $2B_i\ge2e^{-K^3}\gg e^{-2K^3}$.
- The saving $\frac1{40K}\int_{K^{-5}}^{2K^{-5}}\ell\approx\frac{3}{40}K^{-11}$ beats the $O(K^{-13})$ slack, so the contradiction is valid.

### Local comparison, (7)–(8) (verified)
- $D_p(A)/b=\mathbb E_xH(S)+R$ is exact: head noise first, then tail noise, which preserves row means.
- Head bound: an exterior point has mass at most $kp$ and at least $p(1-p)^{k-1}$ per neighbour. This gives $H(S)/h\ge(1-\frac1{16k})(k|S|-2e(S))$. I checked it exhaustively for $k\le4$ at $p=10^{-200}$ and $10^{-300}$, with equality at $S=\{0\}$.
- The branch $R>Kmh$ uses $e(S)\le k|S\setminus\{0\}|$. This is correct.
- The (8) chain uses $\operatorname{Ent}(D+\delta)\ge v\ln\frac1{v+\delta}-v$, which I re-derived.
- Level-set inequality $2\sum_{\{v,w\}}\min(t_v,t_w)\le\sum_wt_w\log_2(\beta/t_w)$: this follows from $2e(N)\le N\log_2N$ plus Jensen on $(0,t_w)$, and Jensen avoids the extra $+t_w/\ln2$ a naive bound would give. I checked 1,800 random weightings on cubes of dimension $\le6$, with max(LHS−RHS) $=0$.
- Charges: large rows keep $t_w(\log_2(1/\beta)-4)\ge2t_w$ because $\beta\le1/64$. Small rows keep $(4k-2)t_w$. Row $0$ keeps $\ge4\alpha$.
- Hence $D\ge h(ka+bm)\ge h(ka+K^{-14}d(A))$. The case where (5) fails is immediate because $d(A)\le a+b\le3a$.

### Partitions (verified)
- If some mass is outside the window, the triangle-inequality argument gives $\mathrm{TV}\ge bK^{-14}$, and Pinsker then gives a deficit $\ge2b^2K^{-28}\gg(k+2)h$, since $h\le(L+1)e^{-L}$. This branch also covers empty labels and tiny cells (non-surjective $f$).
- I confirmed the equality characterization and the cutoff corollary.

### Repairs (cosmetic; no effect on the theorem)
- **R1.** In the proof of (3), replacing $F'$ by $G'$ costs at most $2\,\mathrm{Lip}\sum\mathbb E\lvert G-F\rvert$, where the factor 2 accounts for the mean term. With the stated $40R$ this is $80KR$, not $40KR$. With the sharper $16R$ derived above it is $32KR$. Either way the cost is $\ll mK^{-18}$, because $R\le Kmh$ and $h$ is astronomically small.
- **R2.** Several "Indeed" steps compress nontrivial verifications into a clause. Examples are positivity of $u$ (needed for $\ln u$), the integral form of the $\delta(2+\lvert\ln\delta\rvert)$ estimate when $\xi<\delta$, and the orientation-doubling argument. I checked each one, and each is routine. A written version for a paper would need them spelled out.

### Edge cases
- **$k=1$:** the result reduces to low-noise, $n$-uniform optimality for Boolean functions, which the 2026 all-$p$ proofs supersede. The $K^{-14}d(A)$ stability term is extra. Ky–Tran claim a single-bit stability theorem, but I did not read it, so I cannot say whether it subsumes this.
- **$k=n$:** trivial. **$k=n-1$:** known for all $p$ (Huleihel–Ordentlich).
- **Non-surjective $f$ or tiny cells:** covered by the Pinsker branch. My checker includes both families, and the gap stays positive.
- **$n<k$:** excluded by hypothesis, consistent with the problem.

## Dead ends

- I tried to find a hidden $n$-dependence in the Hölder step for indices with tiny $B_i$, where up to $n$ indices could contribute. It is not there: Cauchy–Schwarz over $i$ pairs $\sqrt{\sum B_i}$ with $\sum_i\lVert\Delta_iP G\rVert_2^2$, and that sum is bounded by $4K\mathbb EG^2$ independently of $n$.
- I looked for a shortcut proof of the multibit low-noise statement from the $k=1$ theorem via the chain rule. It fails for the reason the target and Mahdavifar–Beirami both give: conditioning on earlier output bits destroys the uniform product input law.
- My first tail-symmetric run reported "near-zero gaps". These turned out to be (i) label relabelings, (ii) genuine subcube tilings at tail length 1, where the tail bit can act as a dictator, and (iii) perturbations of weight layers of mass about $10^{-13}$, which are below float64 resolution. The final checker verifies (ii) explicitly and samples perturbed layers from $\mathrm{Bin}(m,1/2)$. It normalizes the gap by the moved mass $d_0$, using $\sum_jd(A_j)\le2d_0$.

## Verification

All runs used `python3 -I -B` from the repository root, and no `__pycache__` was left behind.

- `python3 -I attempts/courtade-kumar-multibit-threshold/code/low_noise_cells.py` printed `Non-subcube cells: 14746` and `Single swaps: 350` in 0.64 s. I recounted by hand: $12862+1796+88+0=14746$ for $k=1,\dots,4$ on $n=4$. These checks are at $p\in\{1/16,1/64\}$, far outside the proved range, and are illustrative only, as the target itself says.
- `python3 -I -B attempts/courtade-kumar-multibit-threshold/code/referee_check.py` took 8.4 s and ended with `all referee checks passed`.
  - **A.** 825 (family, $n$, $k$, $p$) cases for $2\le n\le10$ and $k\le4$. Families: dictator, 1 and 3 random swaps, random balanced, random unbalanced, Hamming-weight intervals, block majorities, tiny cells, non-surjective, $[7,4]$ Hamming syndrome, shortened-Hamming 4-bit syndromes for $n=5..10$, and the non-decision-tree tiling. Noise levels $p\in\{10^{-2},10^{-4},10^{-8}\}$.
    - Every non-tiling has gap $>0$ and every tiling has gap $0$.
    - $\min(\text{gap}/h)/\sum_jd(A_j)=0.619$.
    - For balanced cases at $p=10^{-8}$, the gap agrees with $(E_{\rm cut}-k)\,p\ln(1/p)$ to within 9.3%, consistent with an $O(p)$ remainder.
    - Examples at $p=10^{-4}$: Hamming $[7,4]$ syndrome gap/$h=4.00$, matching $E_{\rm cut}-k=4$. The $n=10$ shortened-Hamming quantizer has gap/$h=6.00$.
  - **B.** All 35,880 (for $k=3$) and 416 (for $k=4$) non-subcube cells of mass $2^{-k}$ on $n=5$. The minimum of $(D-kah)/(ah)$ is $0.430/0.906$ at $p=10^{-6}$ and $0.310/0.737$ at $p=10^{-2}$.
  - **C.** Tail-symmetric quantizers: the label depends on $k\le3$ head bits and the tail Hamming weight, for tail length $m\in\{1,5,20,60,150,400\}$ and $p\in\{10^{-3},10^{-6}\}$, 120 quantizers per $(m,p)$. The gap is always $>0$ apart from verified tilings at $m=1$. The minimum of gap$/(2hd_0)$ ranges over $0.06$–$0.91$, with no trend in $m$.
  - **D.** The Bessel bound (max ratio $0.67$–$0.72$ across runs), the level-set edge inequality (max excess $0$), and the head bound at $p=10^{-200},10^{-300}$ for all $S\subseteq\{0,1\}^k$, $k\le4$ (min slack $0$, attained at the singleton $S=\{0\}$).
- **What this does not establish.** Everything is float64 and nothing is interval-certified. Nothing is tested inside the proved range $L\ge K^{16}$, which is numerically inaccessible. The tail-symmetric family is a structured probe of $n$-uniformity, not an exhaustive one.

## Novelty check and paper-worthiness

**Sources read.**
- Mahdavifar–Beirami arXiv:2609.26444 v2 (28 Sep 2026), full text. I read §I-A (related work) and §VI (multibit; Prop. 12 and Conjecture 13).
- Chandar–Tchamkerten, "Most informative quantization functions," the ITA 2014 note, full text from the author page. It has Theorem 1 (bounds and positive-rate asymptotics) and Theorem 2 (lex suboptimality for large $n$), and no $p\to0$ result.
- The companion "hypercube frontiers" page cited by the target, which covers the high-noise endpoint and $k=2$ $\chi^2$ rigidity only.
- A web search for multibit, low-noise and uniform-in-$n$ coordinate optimality.

**Known from the sources I read.** Huleihel–Ordentlich ($k=n-1$, all $p$), as cited in Mahdavifar–Beirami. Samorodnitsky, Ordentlich–Shayevitz–Weinstein, Yu, and Javanmard–Woodruff (Boolean, high-noise or balanced). Chen–Nair and Durcik–Ivanisvili–Roos–Xie (Boolean low-noise limits via cube isoperimetry), as summarized in Mahdavifar–Beirami §I-A.

**Not read.** Ky–Tran arXiv:2609.31797 and Chen et al. arXiv:2609.24931. I relied on the problem file and Mahdavifar–Beirami's summary for these. Neither is described as treating $k\ge2$.

**Novelty.** No source states an $n$-uniform low-noise theorem for $k\ge2$, so the result appears new. The techniques are a careful combination of known tools: entropy production along the noise semigroup, crossing-edge counting (a semigroup Harper inequality), Bonami–Beckner, and a level-set edge inequality. This is not a priority claim.

**IEEE T-IT four-axis scores** (per `paper/MANUSCRIPT_STANDARDS.md` §2):

| Axis | Score | Reason |
|---|---|---|
| Correctness | 3/5 now; 5/5 is plausible | My line-by-line audit found no gap. However there is no Lean formalization (required by the Lean gate) and no second independent audit yet. |
| Novelty | 3/5 | The first $n$-uniform low-noise result for $k\ge2$, as far as the sources above show. The methods are adaptations of known semigroup and hypercontractive tools. |
| Significance | 2/5 | The cutoff $p\le\exp(-(1000k)^{16})$ is about $\exp(-10^{61})$ for $k=7$. It says nothing about $k^*$: the known counterexamples ($k\ge8$, and the repository's $k=7$ witness) all live near $p=1/2$, which is exactly where the question is decided. The qualitative "$p_0(k)>0$ independent of $n$" is clean but expected. |
| Exposition | 2/5 | Very compressed. Key verifications are folded into single sentences, and the constants are tracked loosely (R1). |

**Recommendation: archive as a paper candidate. Keep it as a strong, verified-by-referee partial-result attempt.** A Note would become reasonable if at least one of these happens:
- the cutoff is improved to something like $p\le c^{k}$ or $p\le c/k$, which seems plausible given the empirical stability constant of about $0.6$;
- it is combined with the uniform high-noise results for $k=2$ and nearly balanced $k=3$ ([codex-new-r1-c](2026-12-12-codex-new-r1-c.md)) into a "both endpoints" note for small $k$;
- it is Lean-formalized under `PaperProofs/`.

**Strongest case for rejection.** The theorem rules out counterexamples only in a regime nobody expected them in, and only at $p\le\exp(-(1000k)^{16})$. That constant has no quantitative value, and a referee would call the result "qualitative compactness with a large-constant certificate". The problem asks for $k^*$, and the decisive behaviour is at high noise. Low-noise optimality for each fixed $n$ is elementary (Harper plus a Taylor expansion, as in gemini-b1 Claim 5), so the only increment is uniformity in $n$. That increment is technically real, but its consequence, that counterexamples need $p$ bounded below by a function of $k$, is weak. The hand proof is also dense enough that a reader cannot check it without re-deriving every constant.

## What remains open

- $k^*\in\{2,\dots,7\}$, given the repository's $k=7$ witness, which I did not re-audit here. Even $k=2$ at intermediate noise is open.
- A polynomial or exponential-in-$k$ low-noise cutoff, as opposed to $\exp(-k^{16})$. One could also try to close the gap between the proved stability constant $K^{-14}$ and the observed constant of about $0.6$.
- An $n$-uniform interval at both endpoints for $k=3$ unbalanced and for $k\ge4$.

## References

- Target: [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) and [code/low_noise_cells.py](code/low_noise_cells.py). Earlier attempts: [2026-12-12-gemini-b1.md](2026-12-12-gemini-b1.md) (Claim 5: fixed-$n$ low-noise expansion and Harper induction) and [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md).
- H. Mahdavifar and A. Beirami, "The most informative bit and beyond: A proof of the Courtade–Kumar conjecture and multibit extensions," arXiv:2609.26444, **v2 (28 Sep 2026), read in full text**: §I-A, §VI (Prop. 12, Conjecture 13), and the reference list.
- V. Chandar and A. Tchamkerten, "Most informative quantization functions," note presented at ITA 2014, author copy at `perso.telecom-paristech.fr/tchamker/CTAT.pdf`, **read (text extraction)**.
- W. Huleihel and O. Ordentlich, "How to quantize $n$ outputs of a binary symmetric channel to $n-1$ bits?" Proc. IEEE ISIT 2017, pp. 91–95. **Cited via Mahdavifar–Beirami; not read directly.**
- T. A. Courtade and G. R. Kumar, IEEE Trans. Inf. Theory 60(8):4515–4525, 2014. A. Samorodnitsky, arXiv:1510.08656. O. Ordentlich, O. Shayevitz, O. Weinstein, ISIT 2016. G. Pichler, P. Piantanida, G. Matz, Ann. Appl. Probab. 28(5), 2018. Kindler–O'Donnell–Witmer (2016). These are background only and were not re-read for this audit.
- R. O'Donnell, *Analysis of Boolean Functions*, Ch. 9 (Bonami–Beckner $(p,q)$ hypercontractivity). Used for the standard statements.
- Companion page `mathematics.distributed.systems/problems/open-information-hypercube-frontiers.html`, read via web fetch. It has no low-noise multibit result.
