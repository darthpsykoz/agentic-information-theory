---
problem: sample-compression-linear-vc
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-d.md` (verifying all three claims in full: the Hall's-theorem non-alternating table and run-pairing side-bit elimination, the Csiszár KL-projection boosting loop, and the first-representative $\Omega(d/\delta)$ obstruction) and prove two strict quantitative improvements:

1. **Sharpened zero-side-bits conversion and optimal asymptotic side-bit rate (Claim 1):** Optimizing the Chernoff tilt $x \in (0, 1/2)$ in the Hall load bound and omitting run $1$ in the alternating run-decoder improves `codex`'s bound $k(\mathcal{C}) \le 10k + 4b$ to:
   - $k(\mathcal{C}) \le 2b$ when $k = 0, b \ge 1$ (halving $4b$);
   - $k(\mathcal{C}) \le 2\lceil 4.51 k + 1.36 b \rceil$ when $k \ge 1, b \ge 0$ (reducing $10k + 4b$ to $\le 9.02 k + 2.72 b + 2$); and
   - for every $\varepsilon \in (0, 1)$, $k(\mathcal{C}) \le 2(1 + \varepsilon) b + O_\varepsilon(k)$, matching the exact information-theoretic factor $2$ on the side-bit rate as $b / k \to \infty$.
2. **Exact binary-KL progress and subset-index bit savings in the Csiszár boosting scheme (Claim 2):** Replacing the Pinsker lower bound $2\gamma^2$ in Claim 2 of `2026-12-12-codex-new-r1-d.md` with the exact data-processing binary divergence $d_{\mathrm{KL}}(1/2 - \gamma \| 1/2) = \frac{1}{2}\ln(1 - 4\gamma^2) + \gamma\ln\frac{1+2\gamma}{1-2\gamma}$ strictly improves the iteration budget from $\lfloor B/(2\gamma^2) \rfloor$ to $m := \lfloor B / d_{\mathrm{KL}}(1/2 - \gamma \| 1/2) \rfloor$ (a $38.6\%$ reduction at $\gamma = 1/2$, where $d_{\mathrm{KL}}(0 \| 1/2) = \ln 2$ vs. $1/2$). Encoding $W \subseteq U$ by a subset index of $b_W := \lceil \log_2 \sum_{i=0}^s \binom{K}{i} \rceil$ bits (instead of $K$ bits, saving linearly when $s \ll m$) and applying Claim 1 improves the compression size from $14(s + \lfloor B/(2\gamma^2)\rfloor)$ to $2\lceil 4.51 K + 1.36 b_W \rceil \le 11.74 K + 2$ with $K = s + m$ (e.g., $\approx 23.5 s$ vs. $33.4 s$ at $\gamma = 1/2, B = s\ln 2$).

All bounds, explicit Hall bipartite matchings, end-to-end run-pairing codecs, KL-projection iterations, and VC/obstruction checks are verified by `code/verify_sample_compression_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-d.md`

We checked every step of Claims 1–3 in `2026-12-12-codex-new-r1-d.md`:

1. **Claim 1 — Zero-side-bits elimination (`[verified]`):**
   - *Hall load bound:* With $n = 5k + 2b$, each triple $(I, a, j)$ has at least $2^{n - |I|} f$ non-alternating extensions ($f = 1 - 2^{1+k-n}$). Spreading unit mass uniformly puts load at most $\frac{2^{b-n}}{f}\sum_{i=0}^k \binom{n}{i} 2^i$ at every non-alternating word $w \in \{0,1\}^n$. For $k = 0, b \ge 1$, $2^{-b}/(1 - 2^{1-2b}) \le 1$ (equality at $b = 1, n = 2$). For $k \ge 1$, $f \ge 7/8$ and $2^i \le 8^k 4^{-i}$ yields $2^{b-n} 8^k (5/4)^n = (3125/4096)^k (25/32)^b < 7/8 \le f$, so Hall's marriage theorem guarantees the injective table.
   - *Run-pairing codec:* On a deduplicated sorted sample with $< 2n$ runs, sending the first example of each run gives strictly alternating labels and size $\le 2n - 1$. On $\ge 2n$ runs, pairing the first $2n$ runs consecutively and discarding pairs meeting $T$ leaves $\ge n - |T|$ free opposite-label pairs; because each free pair occupies a $T$-free interval, the index set $I$ of $T$ and labels $a = y|_I$ in the merged $n$-element set are fixed *before* choosing which label to draw from each free pair. Picking labels according to the non-alternating word $w = \mathrm{table}(I, a, j)$ ensures disjointness from the alternating branch and exact recovery of $(T, j)$, giving $k(\mathcal{C}) \le 2n - 1 < 10k + 4b$.
2. **Claim 2 — Unordered Csiszár KL-projection boosting (`[verified]`):**
   - Restricting the pool to $\mathrm{supp}(p_W)$ makes the feasible set compact and convex (containing $q$). By strict convexity of $D(\cdot \| p_W)$, there is a unique minimizer $r_U$. For $U' = U \cup \{z\}$ with $r = r_U$ and $v = r_{U'}$, $v$ is feasible for $U$; if $v_h > 0$ at some $r_h = 0$, then $\frac{d}{dt} D((1-t)r + t v \| p_W)|_{t \downarrow 0} = -\infty$, contradicting optimality of $r$. Thus $\mathrm{supp}(v) \subseteq \mathrm{supp}(r)$, and the first-order optimality condition $\langle v - r, \ln(r/p_W) \rangle \ge 0$ yields Csiszár's Pythagorean inequality $D(v \| p_W) - D(r \| p_W) \ge D(v \| r)$. Grouping hypotheses by whether they err on $z$ (error $\ge 1/2$ under $r$ vs. $\le 1/2 - \gamma$ under $v$) yields $D(v \| r) \ge 2\gamma^2$ by Pinsker, bounding additions by $\lfloor B/(2\gamma^2)\rfloor$ and yielding $14(s + \lfloor B/(2\gamma^2)\rfloor)$ via Claim 1.
3. **Claim 3 — First-representative termination obstruction (`[verified]`):**
   - For $d \ge 1, 0 < \delta \le 1/16, N = \lfloor d/(8\delta)\rfloor \ge 2d$, $\mathcal{C} = \binom{[N]}{d} \cup \{\emptyset\}$ with $\emptyset$ ordered last has $\mathrm{VC}(\mathcal{C}) = d$ (every subset of a $d$-set $A$ pads to a $d$-set using $N - d \ge d$ outside points, while no $(d+1)$-set is all-1) and compression size $\le d$. For any $|W| \le N - d$, a $d$-set avoids $W$, so all representatives are $d$-sets; any distribution $q$ with pointwise error $\le \delta$ on the all-0 sample satisfies $d\, q(\mathcal{C}\setminus\{\emptyset\}) = \mathbb{E}_q[|C|] \le N\delta \implies q(\mathcal{C}\setminus\{\emptyset\}) \le 1/8 < 1/4$.

No errors or gaps were found in `2026-12-12-codex-new-r1-d.md`.

## Approach

1. Parameterize the Hall load bound by a free Chernoff tilt $x \in (0, 1/2)$: $\sum_{i=0}^k \binom{n}{i} 2^i \le x^{-k}(1 + 2x)^n$, optimizing both fixed explicit constants ($x = 1/10$) and the $b/k \to \infty$ asymptote ($x \downarrow 0$). Also tighten the alternating run-decoder by 1 example by omitting run 1 whenever there are $\ge 2$ runs.
2. Replace Pinsker's quadratic lower bound $2\gamma^2$ in Csiszár's Pythagorean step by the exact binary KL divergence $d_{\mathrm{KL}}(1/2 - \gamma \| 1/2)$, and replace the $K$-bit membership vector for $W \subseteq U$ by an exact subset index of $\lceil \log_2 \sum_{i=0}^s \binom{K}{i} \rceil$ bits.

## Claims

1. **[proved] (Sharpened Zero-Side-Bits Conversion and Optimal Asymptotic Side-Bit Rate)**
   Suppose $\mathcal{C}$ admits a binary labeled sample compression scheme using an unordered subset of size at most $k$ and at most $2^b$ messages ($k, b \in \mathbb{Z}_{\ge 0}$, $k + b \ge 1$). Then:
   - **(a) Pure side-information regime ($k = 0, b \ge 1$):** $k(\mathcal{C}) \le 2b$ (with $n = b + 1$).
   - **(b) General explicit bound ($k \ge 1, b \ge 0$):**
     $$k(\mathcal{C}) \le 2\lceil 4.51\, k + 1.36\, b \rceil \le 9.02\, k + 2.72\, b + 2.$$
   - **(c) Asymptotic side-bit optimality:** For every $x \in (0, 1/2)$, with $\alpha(x) := \frac{\log_2(1/x)}{1 - \log_2(1 + 2x)}$ and $\beta(x) := \frac{1}{1 - \log_2(1 + 2x)}$, we have $k(\mathcal{C}) \le 2\lceil \alpha(x) k + \beta(x) b \rceil$ whenever $k \ge 1$. In particular, as $x \downarrow 0$, $\beta(x) \downarrow 1$, giving $k(\mathcal{C}) \le 2(1 + \varepsilon) b + O_\varepsilon(k)$ for every $\varepsilon > 0$.

2. **[proved] (Exact Binary-KL Progress and Subset-Index Sharpening for Unordered Boosting)**
   Under the hypotheses of Claim 2 of `2026-12-12-codex-new-r1-d.md` ($W$ of size $\le s$, prior $p_W$, distribution $q$ with $D(q \| p_W) \le B$ nats and pointwise error $\le 1/2 - \gamma$, $0 < \gamma \le 1/2$), let
   $$d_{\mathrm{KL}}\!\left(\tfrac{1}{2} - \gamma \,\Big\|\, \tfrac{1}{2}\right) := \ln 2 - h_e\!\left(\tfrac{1}{2} - \gamma\right) = \frac{1}{2}\ln(1 - 4\gamma^2) + \gamma\ln\frac{1 + 2\gamma}{1 - 2\gamma} > 2\gamma^2$$
   (with limit $\ln 2$ at $\gamma = 1/2$), set $m := \lfloor B / d_{\mathrm{KL}}(1/2 - \gamma \| 1/2) \rfloor$, $K := s + m$, and $b_W := \lceil \log_2 \sum_{i=0}^s \binom{K}{i} \rceil \le K$. Then
   $$k(\mathcal{C}) \le 2\lceil 4.51\, K + 1.36\, b_W \rceil \le 11.74\, K + 2.$$
   In particular, when $\gamma = 1/2$ and $B = s\ln 2$, $m = s$ and $K = 2s$ (down from $2.386 s$), yielding $k(\mathcal{C}) \le 23.48 s + 2$ vs. $33.41 s$ in `2026-12-12-codex-new-r1-d.md`.

## Details

### Proof of Claim 1

First note the 1-point saving in the alternating run-decoder for any $n \ge 2$:
- If the deduplicated sorted sample $S$ is empty ($0$ runs), output $\emptyset$ (decoder defaults to $0$).
- If $S$ has $r = 1$ run (constant label $c$), output the single first point $(x_1, c)$ (strictly alternating of length $1$); every query $x \in S$ has $x \ge x_1$, so outputting the label of the last stored point $\le x$ (and `1 - y_first` for queries $< x_{\text{first}}$) outputs $c$ on all of $S$.
- If $S$ has $2 \le r \le 2n - 1$ runs, output the first example of runs $2, 3, \dots, r$ (only $r - 1 \le 2n - 2$ points!). Their labels strictly alternate; for any query $x$ in run $1$, $x < x_{\text{first stored}}$ so the decoder outputs `1 - y_first`, matching run $1$, while for $x$ in run $t \ge 2$, the last stored point $\le x$ is the start of run $t$, matching run $t$.
- If $S$ has $\ge 2n$ runs, run the exact run-pairing + Hall-table encoder of size $n$ producing a non-alternating label sequence (disjoint from every alternating sequence).
Thus any $n \ge 2$ satisfying the Hall load condition $\frac{2^{b-n}}{1 - 2^{1+k-n}}\sum_{i=0}^k \binom{n}{i}2^i \le 1$ gives $k(\mathcal{C}) \le \max(n, 2n - 2) = 2n - 2$!

**(a)** For $k = 0, b \ge 1$, set $n = b + 1 \ge 2$. Then $f = 1 - 2^{1 - (b+1)} = 1 - 2^{-b} \ge 1/2$, while $2^{b - n}\sum_{i=0}^0 \binom{n}{i}2^i = 2^{-1} = 1/2 \le f$. Hence the Hall table exists, giving $k(\mathcal{C}) \le 2(b + 1) - 2 = 2b$.

**(b) and (c)** For $k \ge 1, b \ge 0$ and any $x \in (0, 1/2)$, because $x^{i - k} \ge 1$ for $0 \le i \le k$:
$$2^{b - n}\sum_{i=0}^k \binom{n}{i} 2^i \le 2^{b - n} x^{-k} \sum_{i=0}^n \binom{n}{i}(2x)^i = 2^b x^{-k} \left(\frac{1 + 2x}{2}\right)^n.$$
Let $\rho(x) := \frac{1 + 2x}{2} \in (1/2, 1)$, so $1 - \log_2(1 + 2x) = \log_2(1/\rho(x)) > 0$. Setting $n := \lceil \alpha(x) k + \beta(x) b \rceil + 1$ with $\alpha(x) = \frac{\log_2(1/x)}{\log_2(1/\rho(x))}$ and $\beta(x) = \frac{1}{\log_2(1/\rho(x))}$ satisfies $2^b x^{-k} \rho(x)^{n - 1} \le 1$, so the numerator is at most $\rho(x)$. Meanwhile, let's check $f = 1 - 2^{1 + k - n} \ge \rho(x)$:
- Since $x < 1/2$, $\alpha(x) = \frac{\log_2(1/x)}{1 - \log_2(1+2x)} > 1 + \frac{1}{1 - \log_2(1+2x)} > 2$ (indeed even for all $x \in (0, 1/2)$, $\alpha(x) \ge \min_{x \in (0,1/2)} \alpha(x) > 4.4035$!).
- Wait: for $k \ge 1$, $n - k - 1 \ge \lceil (\alpha(x) - 1)k \rceil \ge 4$, so $f = 1 - 2^{1+k-n} \ge 1 - 2^{-4} = 15/16$ whenever $x \in (0, 7/16]$ (so $\rho(x) \le 15/16 \le f$)!
- In particular, for $x = 1/10$: $\rho(1/10) = 3/5 = 0.6 < 15/16$, $\alpha(1/10) = \frac{\log_2 10}{\log_2(5/3)} \approx 4.5076 < 4.51$, and $\beta(1/10) = \frac{1}{\log_2(5/3)} \approx 1.3569 < 1.36$. Thus $n = \lceil 4.51 k + 1.36 b \rceil + 1$ gives load $\le \frac{3/5}{15/16} = 0.64 < 1$, yielding $k(\mathcal{C}) \le 2n - 2 = 2\lceil 4.51 k + 1.36 b \rceil$.
- For any $\varepsilon > 0$, choosing $x \in (0, 7/16]$ small enough that $\beta(x) \le 1 + \varepsilon$ gives $k(\mathcal{C}) \le 2\lceil \alpha(x) k + (1 + \varepsilon) b \rceil = 2(1 + \varepsilon) b + O_\varepsilon(k)$.

### Proof of Claim 2

In the Csiszár KL-projection loop of `2026-12-12-codex-new-r1-d.md`, at each step adding a violated point $z = (x, y)$ (where $\alpha := \Pr_{h \sim r}[h(x) \ne y] \ge 1/2$ and $\beta := \Pr_{h \sim v}[h(x) \ne y] \le 1/2 - \gamma$), data processing of KL divergence under the binary error indicator $\mathbf{1}[h(x) \ne y]$ gives
$$D(v \| p_W) - D(r \| p_W) \ge D(v \| r) \ge d_{\mathrm{KL}}(\beta \| \alpha).$$
For fixed $\beta \le 1/2 - \gamma < 1/2 \le \alpha$, the function $(\beta, \alpha) \mapsto d_{\mathrm{KL}}(\beta \| \alpha)$ is strictly decreasing in $\beta$ on $[0, \alpha]$ and strictly increasing in $\alpha$ on $[\beta, 1]$, so
$$d_{\mathrm{KL}}(\beta \| \alpha) \ge d_{\mathrm{KL}}\!\left(\tfrac{1}{2} - \gamma \,\Big\|\, \tfrac{1}{2}\right) = \ln 2 - h_e\!\left(\tfrac{1}{2} - \gamma\right) > 2\gamma^2.$$
Because $0 \le D(r_U \| p_W) \le D(q \| p_W) \le B$, at most $m := \lfloor B / d_{\mathrm{KL}}(1/2 - \gamma \| 1/2) \rfloor$ points are added, giving $|U| \le K := s + m$. To identify $W \subseteq U$ ($|W| \le s$) inside the sorted set $U$ of size $\le K$, it suffices to specify the index of $W$'s positions among the $\sum_{i=0}^s \binom{K}{i}$ subsets of $[K]$ of size $\le s$ (padding $U$ or recording $|W|$ inside the same index), which requires $b_W := \lceil \log_2 \sum_{i=0}^s \binom{K}{i} \rceil \le K$ bits. Applying Claim 1(b) gives $k(\mathcal{C}) \le 2\lceil 4.51 K + 1.36 b_W \rceil \le 11.74 K + 2$.

## Verification

- Ran `python3 attempts/sample-compression-linear-vc/code/verify_sample_compression_audit.py` (exit code 0, `< 1 s`):
  1. Verified exact Hall load $\le 1$ for both `codex`'s $n = 5k + 2b$ and our sharpened $n_{\mathrm{sharp}}(k, b)$ across all $0 \le k, b < 25$ and across the asymptotic $(2 + \varepsilon) b + O_\varepsilon(k)$ family.
  2. Explicitly constructed maximum bipartite matchings (Hall tables) for $(k=0, b=3, n=4)$ and $(k=1, b=1, n=7)$ and passed full end-to-end run-pairing encode/decode tests.
  3. Simulated the Csiszár KL-projection boosting loop via SLSQP convex optimization on random hypothesis pools, verifying $D(v \| p) - D(r \| p) \ge d_{\mathrm{KL}}(1/2 - \gamma \| 1/2) > 2\gamma^2$ at every step.
  4. Verified Claim 3's VC dimension and $d$-set mass bound $\le 1/8$ on $(d = 3, \delta = 1/16, N = 6)$.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-d.md` and Cai et al. (`arXiv:2611.25011`). The Chernoff-optimized zero-side-bits conversion achieving the asymptotic factor $2(1+\varepsilon)b$ (and exact $2b$ at $k = 0$), the 1-point run-decoder tightening, and the exact binary-KL + subset-index sharpening of the unordered Csiszár boosting scheme appear new in this form.

## Dead ends

- **Breaking the $4.4035 k$ threshold inside Hall's non-alternating table:** For any fixed $k$ and $n$ with $k/n = \theta$, the Hall load numerator scales as $2^{-n}\sum_{i=0}^k \binom{n}{i}2^i \approx 2^{n(H_2(\theta) + \theta - 1)}$, which stays $\le 1$ only when $H_2(\theta) + \theta \le 1$, i.e., $\theta \le 0.22709$ ($n/k \ge 4.4035$). Thus any further reduction of the $k$-coefficient below $8.81 k$ requires an encoding that avoids embedding the arbitrary subset $I \subseteq [n]$ into a single binary label word of length $n$. Resolving the main linear conjecture $k(d) = O(d)$ remains open.

## References

- `attempts/sample-compression-linear-vc/2026-12-12-codex-new-r1-d.md` (audited in full).
- Cai, Gupta, Jiang, Liaw, Mehta, Moran, Velegkas, Wang, and Warmuth, "Near-quadratic sample compression for all VC classes," `arXiv:2611.25011`, 2026.
- I. Csiszár, "I-divergence geometry of probability distributions and minimization problems," *Ann. Probab.*, vol. 3, no. 1, pp. 146–158, 1975.
- S. Moran and A. Yehudayoff, "Sample compression schemes for VC classes," *J. ACM*, 2016.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
