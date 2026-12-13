---
problem: log-rank-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-c.md` (verifying both Claim 1 and Claim 2 in full: the upper-layer $b$-sampler, the red-blue color-marking cancellation and Markov conditioning for $C_a$, both Göös–Watson unique-disjointness embeddings, the minority-density rank-cleanup lemma, and the Nisan–Wigderson/Gavinsky–Lovett hereditary rectangle reduction) and establish three extensions:

1. **Universal dominance $C_b = O(C_a)$ and explicit constants (Claim 1):** Across the entire parameter cone $0 \le a < b \le d$, $\frac{b}{g}\log_2\frac{d}{b} \le \frac{d-b}{g\ln 2} < \frac{h}{g\ln 2}$, proving that $C_b$ is always bounded above by $O(C_a)$ (and can be exponentially smaller when $b \ll d$). We also supply exact non-asymptotic constants for both upper bounds.
2. **Continuous $[0,1]^d$ nonnegative-threshold factorization generalization and $a = 0$ log-factor saving (Claim 2):** Replacing binary sets $S_x, T_y \subseteq [d]$ by arbitrary continuous vectors $u_x, v_y \in [0, 1]^d$ with $\langle u_x, v_y \rangle \ge b$ on ones and $\le a$ on zeros ($0 \le a < b \le d$, $g = b - a$, or the reversed orientation via $M \mapsto J - M$) preserves the exact bound
   $$D(M) = O\!\left(\left(1 + \frac{b}{g}\log\frac{d}{b}\right)\log^2(r + 2)\right)$$
   with a tighter single-shot sample size $s_{\mathrm{tot}} = \lceil \frac{b}{g}\ln(32(r+1)^2) \rceil$. Moreover, at the nonnegative-rank endpoint $a = 0$, the adverse probability vanishes at $s = 1$, shaving off a full $\log(r + 2)$ factor to recover $D(M) = O(\log(d/b + 2)\log(r + 2))$.
3. **Total vs. promise-independent separation on the exact HLS parameters $(d = 2u, a = u, b = u + 1)$ (Claim 3):** Every total $(d, a, b)$ two-intersection matrix has $\operatorname{rank}_{\mathbb{R}}(M) \le d + 1$, so the Log-Rank Conjecture implies an exponential separation ($\mathrm{polylog}(d)$ vs. $\Omega(d)$) between tailored total-family SBP samplers and the promise-independent samplers ruled out by Claim 1. Conversely, an explicit total $(d = 2u, a = u, b = u + 1)$ family built from padded Inner Product $\mathrm{IP}_m$ ($u = 2^m$) has tailored SBP cost $\Omega(\log u)$ by a 3-line Lindsey-lemma argument.

All identities, embeddings, cleanup steps, and bounds are independently verified by `code/verify_log_rank_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-c.md`

We checked every step of Claims 1 and 2 in `2026-12-12-codex-new-r1-c.md`:

1. **Claim 1 — Upper bounds (`[verified]`):**
   - *Upper bound on $C_b$:* Drawing $s = \lceil b/g \rceil$ i.i.d. uniform elements of $[d]$ gives acceptance $(b/d)^s =: \alpha$ on layer $b$ and $(a/d)^s = \alpha(1 - g/b)^{\lceil b/g \rceil} \le \alpha e^{-1} < \alpha/2$ on layer $a$ (and likewise under the inequalities $\ge b$ vs. $\le a$). Because $g \le b$, $\lceil b/g \rceil < 2b/g$, yielding $C_b \le 1 + \lceil b/g \rceil \log_2(d/b) = O(1 + \frac{b}{g}\log\frac{d}{b})$.
   - *Upper bound on $C_a$:* Setting $A = [d]\setminus S$, $B = [d]\setminus T$ gives $|A \cup B| = d - |S \cap T| \in \{h, h - g\}$ (with $|A|, |B| \le h$ on layer $a$). Marking coordinates independently with $p = 1 - q$, $q = 4^{-1/g}$, $L = \lceil 4ph \rceil$, coloring marks red/blue, and multiplying by local coin probabilities $2^{m_U - L} q^{h - |U|} \in [0, 1]$ cancels $2^{m_A + m_B}$ on $M \cap A \cap B = \emptyset$ and kills acceptance on $M \cap A \cap B \ne \emptyset$. Averaging over $M$ yields exact acceptance probability $2^{-2L} q^{2h - |A \cup B|} \Pr[m_A, m_B \le L \mid M \cap A \cap B = \emptyset]$. Since $\mathbb{E}[m_A + m_B \mid M \cap A \cap B = \emptyset] \le 2ph \le L/2$, Markov bounds the conditional factor in $[1/2, 1]$, giving $\ge \alpha := \frac{1}{2} 2^{-2L} q^h$ on layer $a$ and $\le 2^{-2L} q^{h+g} = \alpha/2$ on layer $b$, with $C_a \le 4 + \frac{(8\ln 4 + 2)h}{g} = O(h/g)$.
2. **Claim 1 — Lower bounds (`[verified]`):**
   - Checking membership in a sampled rectangle costs 2 public-coin bits, so $\mathrm{SBP} \le 1 + C_j$. By Göös–Watson (2016, Cor. 1.2 & §1.4), favoring Disjointness over Unique Intersection on $n$ bits costs $\Omega(n)$ in SBP.
   - For $C_a$, $a$ common coordinates plus $n = \lfloor h/g \rfloor$ blocks of size $g$ use $a + ng \le d$ coordinates and map $(0, 1)$ collisions to $(a, b)$, yielding $C_a = \Omega(h/g)$.
   - For $C_b$, $m$ blocks of $g \cdot 2^k$ coordinates plus $b - mg$ common coordinates use $b + mg(2^k - 1) \le d$ coordinates (valid whenever $mg \le b$ and $mg(2^k - 1) \le d - b$) and map disjoint pairs to $b$ and unique-collision pairs to $b - g = a$. Taking $(m = \lfloor b/g \rfloor, k = \lfloor \log_2(d/b) \rfloor)$ for $d \ge 2b$ and $(k = 1, m = \lfloor (d-b)/g \rfloor)$ for $b \le d < 2b$ (using $b\log_2(d/b) \le (d-b)/\ln 2$ and $C_b \ge 1$) yields $C_b = \Omega(1 + \frac{b}{g}\log\frac{d}{b})$ uniformly.
3. **Claim 2 — Sampling to deterministic communication (`[verified]`):**
   - *Minority-density cleanup:* If $E \in \{0,1\}^{p \times q}$ has rank $\le R = r + 1$ and density $\le 1/(4R)$, at least $p/2$ rows have density $\le 1/(2R)$; deleting the supports of at most $R$ basis rows among them leaves $\ge q/2$ columns on which every retained row vanishes, giving a monochromatic rectangle of relative area $\ge 1/4$.
   - *One-sided amplification:* When $\delta > 1/(4R)$, intersecting $t = \lceil\log_2(32 R^2)\rceil$ independent $C_b$-samples gives $\mathbb{E}[u - 4Rv] \ge \alpha^t/(8R)$, guaranteeing a rectangle of area $\ge \alpha^t/(8R)$ with zero fraction $\le 1/(4R)$, hence a monochromatic rectangle of area $\ge \alpha^t/(32R)$. Nisan–Wigderson's hereditary rectangle lemma (Gavinsky–Lovett Lemma 3.2) then yields $D(M) = O\big((1 + \frac{b}{g}\log\frac{d}{b})\log^2(r + 2)\big)$.

No errors or gaps were found in `2026-12-12-codex-new-r1-c.md`.

## Approach

1. Compare the two sharp costs $C_b$ and $C_a$ directly via the elementary inequality $\ln(d/b) \le (d-b)/b$.
2. Extend the $b$-sampler from indicator vectors $\mathbf{1}_{S_x}, \mathbf{1}_{T_y} \in \{0,1\}^d$ to continuous nonnegative vectors $u_x, v_y \in [0,1]^d$ by folding independent local coin flips of probabilities $u_x(i)$ and $v_y(i)$ into the rectangle distribution, and optimize the total draw count $s_{\mathrm{tot}}$ in a single shot (avoiding repeated ceiling rounding) while tracking the $a = 0$ exact-zero-false-positive degeneration.
3. Contrast promise-independent samplers against total-family samplers on the exact Hambardzumyan–Lovett–Shirley (HLS) parameters $(d = 2u, a = u, b = u + 1)$ using the real-rank bound $\operatorname{rank}_{\mathbb{R}}(M) \le d + 1$ and Lindsey's lemma on padded $\mathrm{IP}_m$.

## Claims

1. **[proved] (Universal Dominance $C_b = O(C_a)$ and Explicit Constants)**
   For every integer triple $0 \le a < b \le d$ with $g = b - a$ and $h = d - a$,
   $$C_b \le 1 + \left\lceil \frac{b}{g} \right\rceil \log_2\frac{d}{b} \le 1 + \frac{2(d - b)}{g\ln 2} < 1 + \frac{2 h}{g\ln 2}, \qquad C_a \le 4 + \frac{(8\ln 4 + 2) h}{g}.$$
   In particular, $C_b = O(C_a)$ uniformly across the entire parameter cone, while $C_a / C_b = \Theta(d / \log d)$ at $(a, b) = (0, 1)$.

2. **[proved] (Continuous $[0,1]^d$ Nonnegative-Threshold Generalization and $a = 0$ Log-Factor Saving)**
   Let $M \in \{0,1\}^{\mathcal{X} \times \mathcal{Y}}$ have real rank $r$, and suppose there exist vectors $u_x, v_y \in [0, 1]^d$ and reals $0 \le a < b \le d$ ($g := b - a$) such that either:
   - $\langle u_x, v_y \rangle \ge b$ whenever $M_{xy} = 1$ and $\langle u_x, v_y \rangle \le a$ whenever $M_{xy} = 0$, or
   - the reversed orientation holds ($\langle u_x, v_y \rangle \le a$ on ones and $\ge b$ on zeros).
   Then
   $$D(M) = O\!\left(\left(1 + \frac{b}{g}\log\frac{d}{b}\right)\log^2(r + 2)\right),$$
   achieved via a single-shot sample of $s_{\mathrm{tot}} = \lceil \frac{b}{g}\ln(32(r+1)^2) \rceil$ coordinates. Moreover, when $a = 0$, the adverse probability vanishes at $s = 1$, improving the bound by a full logarithmic factor to
   $$D(M) = O\!\left(\log\!\left(\frac{d}{b} + 2\right)\log(r + 2)\right)$$
   (which recovers the classical $O(\log(\operatorname{rank}_+(M) + 2)\log(r + 2))$ nonnegative-rank bound at $b = 1$).

3. **[proved] (Total vs. Promise-Independent Separation on the Exact HLS Parameters)**
   - **(a) Conditional exponential separation:** For every total two-intersection matrix $M$ with $|S_x \cap T_y| \in \{a, b\}$ on all of $\mathcal{F} \times \mathcal{G} \subseteq 2^{[d]} \times 2^{[d]}$, $\operatorname{rank}_{\mathbb{R}}(M) \le d + 1$. Consequently, if the Log-Rank Conjecture holds, every total $(d = 2u, a = u, b = u + 1)$ family admits a tailored rectangle sampler of SBP cost $O(\mathrm{polylog}(u))$, exponentially separating tailored total-family samplers from the promise-independent cost $C_b = \Theta(u)$ and $C_a = \Theta(u)$ of Claim 1.
   - **(b) Unconditional $\Omega(\log u)$ lower bound on total HLS families:** For every $m \ge 3$ and $u = 2^m$, there exists an explicit total $(d = 2u, a = u, b = u + 1)$ family $\mathcal{F} \times \mathcal{G}$ (representing $\mathrm{IP}_m$, with $\operatorname{rank}_{\mathbb{R}}(M) = u - 1$) whose tailored SBP cost satisfies $\mathrm{SBP}(M) \ge m/2 - 2 = \frac{1}{2}\log_2 u - 2$.

## Details

### Proof of Claim 1

From the verified upper bounds in `2026-12-12-codex-new-r1-c.md`, $C_b \le 1 + \lceil b/g \rceil \log_2(d/b)$ and $C_a \le 4 + \frac{(8\ln 4 + 2)h}{g}$. Since $b/g \ge 1$, $\lceil b/g \rceil < 2b/g$, and since $\ln(1 + x) \le x$ for $x \ge 0$,
$$\frac{b}{g}\log_2\frac{d}{b} = \frac{b}{g\ln 2}\ln\!\left(1 + \frac{d - b}{b}\right) \le \frac{d - b}{g\ln 2} < \frac{d - a}{g\ln 2} = \frac{h}{g\ln 2}.$$
Combining with Claim 1's matching lower bound $C_a = \Omega(h/g)$ gives $C_b = O(C_a)$ uniformly. At $(a, b) = (0, 1)$, $C_b = \Theta(\log d)$ while $C_a = \Theta(d)$.

### Proof of Claim 2

If the reversed orientation holds, replace $M$ by $\bar{M} = J - M$, which has $D(\bar{M}) = D(M)$ and $\operatorname{rank}_{\mathbb{R}}(\bar{M}) \le r + 1$. Thus assume $\langle u_x, v_y \rangle \ge b$ on ones and $\le a$ on zeros, and set $R := r + 1$ (or $r + 2$ after complementing).

For any integer $s \ge 1$, define a rectangle distribution $\mathcal{D}_s$ as follows: draw $i_1, \dots, i_s \sim \mathrm{Unif}([d])$ i.i.d., and draw independent uniform thresholds $\xi_1, \dots, \xi_s, \zeta_1, \dots, \zeta_s \sim \mathrm{Unif}[0, 1]$. Put $A := \{x : \forall j \in [s],\, \xi_j \le u_x(i_j)\}$ and $B := \{y : \forall j \in [s],\, \zeta_j \le v_y(i_j)\}$. Then $A \times B$ is a combinatorial rectangle whose exact inclusion probability on any pair $(x, y)$ is
$$\Pr[(x, y) \in A \times B] = \prod_{j=1}^s \left(\frac{1}{d}\sum_{i=1}^d u_x(i) v_y(i)\right) = \left(\frac{\langle u_x, v_y \rangle}{d}\right)^s.$$
- **General case ($a > 0$):** Choose $s_{\mathrm{tot}} := \lceil \frac{b}{g}\ln(32 R^2) \rceil$ in a single shot. On ones, inclusion probability is at least $\beta := (b/d)^{s_{\mathrm{tot}}}$; on zeros, it is at most $(a/d)^{s_{\mathrm{tot}}} = \beta(1 - g/b)^{s_{\mathrm{tot}}} \le \beta e^{-s_{\mathrm{tot}} g/b} \le \beta / (32 R^2)$. In any submatrix with one-density $\delta > 1/(4R)$, the expected relative $1$-mass $u$ and $0$-mass $v$ satisfy
  $$\mathbb{E}[u - 4 R v] \ge \beta\left(\frac{1}{4R} - \frac{4R}{32 R^2}\right) = \frac{\beta}{8R}.$$
  By the minority-density rank-cleanup lemma, some monochromatic rectangle has relative area at least $\beta / (32 R)$. Since $\log_2(32 R / \beta) = O(\log R + s_{\mathrm{tot}}\log_2(d/b)) = O\big((1 + \frac{b}{g}\log\frac{d}{b})\log(r + 2)\big)$, the Nisan–Wigderson/Gavinsky–Lovett hereditary rectangle lemma yields $D(M) = O\big((1 + \frac{b}{g}\log\frac{d}{b})\log^2(r + 2)\big)$.
- **Zero-overlap case ($a = 0$):** At $s = 1$, every $0$-entry has inclusion probability $\langle u_x, v_y \rangle / d = 0$, so every rectangle in the support of $\mathcal{D}_1$ is already $1$-monochromatic! In any submatrix with one-density $\delta > 1/(4R)$, $\mathbb{E}[u] \ge (b/d)\delta > b/(4Rd)$, so some $1$-monochromatic rectangle has relative area $\ge b/(4Rd)$ (no $t$-fold intersection or cleanup needed). Applying the hereditary rectangle lemma gives $D(M) = O(\log(4Rd/b)\log(r + 2)) = O(\log(d/b + 2)\log(r + 2))$ (and for a rank-$d$ nonnegative factorization $M = U V^T$, rescaling each column of $U, V$ by its $\ell_\infty$ norm so $u_x, v_y \in [0, 1]^d$ preserves $\langle u_x, v_y \rangle = M_{xy} \in \{0, 1\}$, giving $b = 1, a = 0$ and $D(M) = O(\log(\operatorname{rank}_+(M) + 2)\log(r + 2))$).

### Proof of Claim 3

**(a)** Because $|S_x \cap T_y| \in \{a, b\}$ for every $(x, y) \in \mathcal{F} \times \mathcal{G}$, the matrix $M_{xy} = \frac{1}{b-a}(\langle \mathbf{1}_{S_x}, \mathbf{1}_{T_y} \rangle - a)$ is an affine rank-$1$ shift of a matrix of rank at most $d$, hence $\operatorname{rank}_{\mathbb{R}}(M) \le d + 1$. Since $\mathrm{SBP}(M) \le D(M)$, the Log-Rank Conjecture implies $\mathrm{SBP}(M) \le C(\log_2(d + 3))^c = O(\mathrm{polylog}(u))$ for $d = 2u$, whereas Claim 1 forces $C_b = \Theta(u)$ and $C_a = \Theta(u)$ for any promise-independent sampler.

**(b)** Let $u = 2^m$ ($m \ge 3$) and take universe $[2u] = \{0, \dots, u-1\} \cup \{u, \dots, 2u-1\}$. Identify $\{0, \dots, u-1\}$ with $\mathbb{F}_2^m$, and for each $x, y \in \mathbb{F}_2^m$ define
$$S_x := \{x\} \cup \{u, \dots, 2u-1\}, \qquad T_y := \{z \in \mathbb{F}_2^m : \langle z, y \rangle_{\mathbb{F}_2} = 1\} \cup \{u, \dots, 2u-1\}.$$
Then $|S_x \cap T_y| = u + \mathrm{IP}_m(x, y) \in \{u, u + 1\}$ for every pair $(x, y)$, so $(\mathcal{F}, \mathcal{G})$ is a total $(d = 2u, a = u, b = u + 1)$ family representing $M = \mathrm{IP}_m$ (which has $\operatorname{rank}_{\mathbb{R}}(M) = u - 1$). Let $M_{\pm} = J - 2M = ((-1)^{x \cdot y})_{x,y}$; all singular values of $M_{\pm}$ equal $\sqrt{u}$, so by Lindsey's lemma every combinatorial rectangle $R = A \times B$ satisfies
$$\#1(R) - \#0(R) = -\langle \mathbf{1}_A, M_{\pm} \mathbf{1}_B \rangle \le \sqrt{u}\sqrt{|A||B|} \le u^{3/2}.$$
If a rectangle distribution $\mathcal{D}$ achieves inclusion probability $\ge \alpha$ on ones and $\le \alpha/2$ on zeros, then using $\#1(M) = u(u-1)/2$ and $\#0(M) = u(u+1)/2$,
$$u^{3/2} \ge \mathbb{E}_{R \sim \mathcal{D}}[\#1(R) - \#0(R)] \ge \alpha \frac{u(u-1)}{2} - \frac{\alpha}{2}\frac{u(u+1)}{2} = \frac{\alpha}{4}(u^2 - 3u).$$
For $m \ge 3$ ($u \ge 8$), $u^2 - 3u \ge \frac{5}{8} u^2 > \frac{1}{2} u^2$, giving $\alpha \le 8 u^{-1/2}$ and $\log_2(1/\alpha) \ge \frac{m}{2} - 3$ (hence $1 + \log_2(1/\alpha) \ge \frac{m}{2} - 2$).

## Verification

- Ran `python3 attempts/log-rank-conjecture/code/verify_log_rank_audit.py` (exit code 0, `< 1 s`):
  1. Exhaustively enumerated all $2^d$ mark subsets for $(d, a, b) \in \{(6,1,3), (7,2,3), (8,2,5)\}$, confirming the exact acceptance formula of the red-blue color-marking sampler, the Markov $\ge 1/2$ lower bound, and the $\ge \alpha$ vs. $\le \alpha/2$ separation.
  2. Verified both Göös–Watson unique-disjointness embeddings across all $0 \le a < b \le d < 20$ plus an explicit bit-level test at $(d=40, a=1, b=7)$.
  3. Verified the minority-density rank-cleanup lemma across $30$ random low-rank $\{0,1\}$ matrices (monochromatic area $\ge 1/4$).
  4. Verified universal dominance $(b/g)\log_2(d/b) \le (d-b)/(g\ln 2) < h/(g\ln 2)$ across all $0 \le a < b \le d \le 60$ and exact enumeration of the continuous $[0,1]^d$ sampler probability $(\langle u, v \rangle / d)^s$.
  5. Verified the total $(d = 2u, a = u, b = u + 1)$ padded $\mathrm{IP}_m$ family ($m = 2, 3, 4$), its exact rank $u - 1$, singular values $\sqrt{u}$, and Lindsey tailored-SBP bound.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-c.md`, Hambardzumyan–Lovett–Shirley (CCC 2026), Göös–Watson (2016), and Gavinsky–Lovett (2014). The continuous $[0,1]^d$ nonnegative-threshold extension unifying binary two-intersection sets with $\operatorname{rank}_+(M)$ (including the $a = 0$ log-factor drop), the universal $C_b = O(C_a)$ dominance, and the total-HLS vs. promise-independent separation appear new in this form.

## Dead ends

- **Using the $C_a$ color sampler to beat Claim 2 in dense regimes:** Although replacing $h$ by $d$ yields an inequality-safe color sampler of cost $O(d/g)$ for the complemented orientation $|S_x \cap T_y| \le a$ vs. $\ge b$, Claim 1 shows that $\frac{b}{g}\log_2\frac{d}{b} \le \frac{d-b}{g\ln 2} < \frac{h}{g\ln 2}$ holds everywhere on $0 \le a < b \le d$. Hence the $C_b$ sampler (applied to $M$ or $J - M$) already dominates the $C_a$ sampler across all parameter regimes.

## References

- `attempts/log-rank-conjecture/2026-12-12-codex-new-r1-c.md` (audited in full).
- L. Hambardzumyan, S. Lovett, and M. Shirley, *Proc. CCC*, LIPIcs vol. 383, 2026.
- M. Göös and T. Watson, "Communication complexity of set-disjointness for all probabilities," *Theory of Computing*, vol. 12, art. 9, 2016.
- D. Gavinsky and S. Lovett, "En route to the log-rank conjecture: new reductions and equivalent formulations," *Proc. ICALP*, 2014.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
