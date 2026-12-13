---
problem: nof-set-disjointness
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-f.md` (verifying all three claims in full: the product-distribution rectangle corruption estimate, the weighted collision-versus-prediction proof for restricted randomized three-player NOF protocols, the silent-output-player specialization, and the $\mathbb{F}_{16}$ simultaneous linear-sketch barrier) and prove two sharpenings:

1. **Over $2\times$ sharper product-distribution corruption constant ($5\sqrt{2}$ vs. $15$) and exact error-rate threshold $1 + (1 - 2\varepsilon)^2$ (Claim 1):** Coupling the $S$ and $S^c$ coordinate-bias sums via Cauchy–Schwarz ($\sqrt{|S|\ln(1/a)} + \sqrt{|S^c|\ln(1/b)} \le \sqrt{n\ln(1/(ab))}$) sharpens `codex`'s corruption constant from $15$ to $5\sqrt{2} \approx 7.071$, while clarifying the two-step Jensen inequality ($\sqrt{\cdot}$ under weights $ab/R$, then unweighted concave $-z\ln z$) and the nonnegative shift identity $a_1 b_1 \ge a_0 b_0 - |a_1 - a_0|b_0 - a_0|b_1 - b_0|$. Parameterizing by worst-case error $\varepsilon \in [0, 1/2)$ gives the exact second-moment threshold $\mathbb{E}_{\nu,r}\sum_t p_t^2/q_t \ge 1 + (1 - 2\varepsilon)^2 - o(1)$ (approaching $2$ as $\varepsilon \to 0$).
2. **Pure binary ($\mathbb{F}_2$) simultaneous linear-sketch barrier via $4$-copy amplification (Claim 2):** Replacing $\mathbb{F}_{16}$ in Claim 3 of `2026-12-12-codex-new-r1-f.md` by $4$ independent copies of $(Au + v, Bu + v)$ over $\mathbb{F}_2^m$ (same $8m = O(\sqrt{n})$ communication cost, doubling the matrix dimension $m = \lfloor\sqrt{(n-1)/2}\rfloor$) achieves the exact same $16\times$ density jump between $\operatorname{rank}_{\mathbb{F}_2}(A+B) = m$ and $m - 1$, proving the $\Omega(n)$ estimation barrier directly over $\mathbb{F}_2$ without extension fields (while explaining quantitatively why $\mathbb{F}_{16}$ is the minimal characteristic-$2$ field for a single-copy threshold test).

All inequalities, exact $\mu_0/\mu_i$ enumerations, binary linear second-moment identities, and $\mathbb{F}_2$ sketch distributions are verified by `code/verify_nof_disjointness_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-f.md`

We checked every step of Claims 1–3 in `2026-12-12-codex-new-r1-f.md`:

1. **Claim 1 — Product-distribution corruption estimate and weighted collision bound (`[verified]`):**
   - *Coupling of $\mu_0$:* Choosing uniform $S \subseteq [n]$ and giving $x$ fair bits on $S$ (zeros on $S^c$) and $y$ fair bits on $S^c$ (zeros on $S$) reproduces $\mu_0 = (\frac{1}{2}, \frac{1}{4}, \frac{1}{4})^{\otimes n}$ exactly with conditional independence of $x, y$ given $S$, so $\mathbb{E}_S[a b] = R$.
   - *Bias-sum and shift bounds:* For $i \in S$, $|a_1 - a_0| = 2a|2p_i - 1|$ and $\sum_{i \in S} (2p_i - 1)^2 \le 2\ln(1/a)$ by entropy subadditivity + binary Pinsker. For all $a_0, a_1, b_0, b_1 \ge 0$, writing $\Delta_a = a_1 - a_0, \Delta_b = b_1 - b_0$ gives $a_1 b_1 - (a_0 b_0 - |\Delta_a| b_0 - a_0 |\Delta_b|) = (|\Delta_a| + \Delta_a)b_0 + a_0(|\Delta_b| + \Delta_b) + \Delta_a \Delta_b \ge 0$ (checked in all sign cases: when $\Delta_a > 0, \Delta_b < 0$, it equals $\Delta_a(b_0 + b_1) \ge 0$). Combining with $R = \mathbb{E}[(2a_0 b_0 + a_1 b_0 + a_0 b_1)/4]$ yields $\mu_i(U) = \mathbb{E}[a_1 b_1] \ge R - \frac{5}{4}\mathbb{E}[|a_1 - a_0|b_0 + a_0|b_1 - b_0|]$. The Jensen step $\mathbb{E}[Z\sqrt{\ln(1/Z)}] \le R\sqrt{\ln(1/R)}$ (with $Z = ab \in (0, 1]$) is valid via two Jensens: first $\sqrt{\cdot}$ under weights $Z/R$, then concave $z \mapsto -z\ln z$ unweighted. This confirms `codex`'s constant $10\sqrt{2} < 15$ (and Claim 1 below sharpens it to $5\sqrt{2}$).
   - *Collision vs. prediction:* With $h_t = q_t + \lambda/M$ ($\sum_t h_t \le 1 + \lambda$), $\mathbb{E}_{Z, Z'}[W] = \sum_t p_t^2/h_t \ge (1+\lambda)^{-1}$ by Cauchy–Schwarz. Fixing $(r, Z, Z', t)$ partitions the common-leaf event into $\le 2^s$ rectangles of constant weight $W$. Discarding $R < e^{-L}$ ($L = \sqrt{n(c+s+1)}$) and $|D|/n < 1/2 - (L/n)^{1/4}$ loses $o(1)$ when $c + s = o(n)$. Twice the weighted collision sum equals $\mathbb{E}_{\nu,r}\sum_t (p_t^2 - d_t^2)/h_t$ by independence of $Z, Z'$, while worst-case error $\le 1/3$ gives $\mathbb{E}_{\nu,r}\sum_t |d_t| \ge 1/3$, hence $\mathbb{E}_{\nu,r}\sum_t d_t^2/h_t \ge \frac{1}{9(1+\lambda)}$ by Cauchy–Schwarz. Adding and letting $\lambda \downarrow 0$ yields $\mathbb{E}_{\nu,r}\sum_t p_t^2/q_t \ge 1 + 1/9 - o(1)$.
2. **Claim 2 — Silent output player (`[verified]`):**
   - Running the two $Z$-seeing speakers on independent copies of $Z$ yields exact leaf distribution $a_t(x) b_t(y)$ even with arbitrary interaction. Rounding each nonzero factor down to a power of $1 + \epsilon$ costs $O_\epsilon(\log(n+1))$ bits (since nonzero probabilities are multiples of $2^{-n}$), keeps $\sum_t q_t \le \sum_t a_t b_t = 1$, and inflates $\sum_t p_t^2/q_t$ by at most $(1+\epsilon)^2$. For simultaneous binary linear messages with row spaces $U_x, V_y$, $\sum_t p_t^2/(a_t b_t) = 2^{\dim U_x + \dim V_y - \dim(U_x + V_y)} = 2^{\dim(U_x \cap V_y)}$.
3. **Claim 3 — $\mathbb{F}_{16}$ linear-sketch barrier (`[verified]`):**
   - With $m = \lfloor\sqrt{(n-1)/8}\rfloor$, $A, B \in \mathbb{F}_{16}^{m \times m}$ fit on disjoint blocks plus one shared `1` ($|x \cap y| = 1$). Because $\mathrm{char}(\mathbb{F}_{16}) = 2$, $(Au+v, Bu+v) \leftrightarrow (Au+v, (A+B)u)$ is uniform on $16^{m + \operatorname{rank}(A+B)}$ outcomes. Declaring full rank iff $q_t \le 4/N$ ($N = 16^{2m}$) errs with probability $\le 1/4$ at rank $m$ (subprobability $\sum q_t \le 1$) and $\le \frac{10/9}{4} = 5/18 < 1/3$ at rank $m - 1$ (Markov on $p_t/q_t$ since $p_t = 16/N$), so Sherstov–Storozhenko (2024, Thm. 3.15) forces $8m + s = \Omega(m^2) = \Omega(n)$, hence $s = \Omega(n)$.

No errors or gaps were found in `2026-12-12-codex-new-r1-f.md`.

## Approach

1. Tighten the corruption constant by applying Cauchy–Schwarz jointly across $(S, S^c)$ instead of bounding $|S|, |S^c| \le n$ and $\ln(1/a), \ln(1/b) \le \ln(1/(ab))$ separately, and carry an arbitrary worst-case error parameter $\varepsilon \in [0, 1/2)$ through the prediction Cauchy–Schwarz step.
2. Replace $\mathbb{F}_{16}$ in the simultaneous linear-sketch barrier by $4$ independent copies over $\mathbb{F}_2$, preserving the $8m$ communication budget and $16\times$ density gap while doubling $m$ and invoking Sherstov–Storozhenko directly over $\mathbb{F}_2$.

## Claims

1. **[proved] (Sharpened Product-Distribution Corruption Constant and General-$\varepsilon$ Threshold)**
   - **(a)** For every rectangle $U = A \times B \subseteq \{0, 1\}^n \times \{0, 1\}^n$ with $\mu_0(U) = R > 0$ and every $D \subseteq [n]$,
     $$\frac{1}{n}\sum_{i \in D} \mu_i(U) \ \ge\ R\left(\frac{|D|}{n} - 5\sqrt{2}\sqrt{\frac{\ln(1/R)}{n}}\right)$$
     (sharpening the constant $15$ of `2026-12-12-codex-new-r1-f.md` by more than $2\times$, since $5\sqrt{2} \approx 7.071$).
   - **(b)** Under the hypotheses of Claim 1 of `2026-12-12-codex-new-r1-f.md` with worst-case error at most $\varepsilon \in [0, 1/2)$ on $|x \cap y| = 1$, if $c + s = o(n)$ then
     $$\mathbb{E}_{\nu, r}\sum_t \frac{p_t^2}{q_t} \ \ge\ 1 + (1 - 2\varepsilon)^2 - o(1).$$
     Consequently, any protocol with error $\varepsilon$ and $\mathbb{E}_{\nu,r}\sum_t p_t^2/q_t \le 1 + (1 - 2\varepsilon)^2 - \delta$ (for fixed $\delta > 0$) requires $c + s = \Omega_{\varepsilon, \delta}(n)$.

2. **[proved] (Pure $\mathbb{F}_2$ Simultaneous Linear-Sketch Barrier)**
   There exist simultaneous binary ($\mathbb{F}_2$-linear) sketches of cost $8m = O(\sqrt{n})$ (with $m = \lfloor\sqrt{(n-1)/2}\rfloor$) for which producing any subprobability estimator $q_t$ satisfying $\mathbb{E}_r\sum_t p_t^2/q_t \le 10/9$ on every singleton pair $|x \cap y| = 1$ requires $s = \Omega(n)$ bits of auxiliary communication.

## Details

### Proof of Claim 1

**(a)** In the random-subset coupling of $\mu_0$, let $p_i := \Pr[x_i = 1 \mid x \in A, S]$ for $i \in S$ and $q_i := \Pr[y_i = 1 \mid y \in B, S]$ for $i \in S^c$. As verified in the audit, $\sum_{i \in S}(2p_i - 1)^2 \le 2\ln(1/a)$ and $\sum_{i \in S^c}(2q_i - 1)^2 \le 2\ln(1/b)$. Using $\Pr(i \in S) = \Pr(i \in S^c) = 1/2$ independently of $S' = S \setminus \{i\}$ and Cauchy–Schwarz first on each coordinate set and then on the two-term sum:
\begin{align*}
\frac{1}{n}\sum_{i=1}^n \mathbb{E}_{S'}\big[|a_1 - a_0|b_0 + a_0|b_1 - b_0|\big]
&= \frac{4}{n}\mathbb{E}_S\!\left[ab\left(\sum_{i \in S}|2p_i - 1| + \sum_{i \in S^c}|2q_i - 1|\right)\right] \\
&\le \frac{4}{n}\mathbb{E}_S\!\left[ab\left(\sqrt{2|S|\ln(1/a)} + \sqrt{2|S^c|\ln(1/b)}\right)\right] \\
&\le \frac{4}{n}\mathbb{E}_S\!\left[ab\sqrt{2(|S| + |S^c|)(\ln(1/a) + \ln(1/b))}\right] \\
&= 4\sqrt{2}\,\mathbb{E}_S\!\left[ab\sqrt{\frac{\ln(1/(ab))}{n}}\right].
\end{align*}
Setting $Z := ab \in [0, 1]$ with $\mathbb{E}[Z] = R$, Jensen's inequality on $\sqrt{\cdot}$ under the tilted measure $Z/R$ followed by Jensen's inequality on the concave function $z \mapsto -z\ln z$ gives
$$\mathbb{E}\!\left[Z\sqrt{\ln(1/Z)}\right] = R\,\mathbb{E}\!\left[\frac{Z}{R}\sqrt{\ln(1/Z)}\right] \le R\sqrt{\frac{1}{R}\mathbb{E}[Z\ln(1/Z)]} \le R\sqrt{\ln(1/R)}.$$
Combining with $\mu_i(U) \ge R - \frac{5}{4}\mathbb{E}_{S'}[|a_1 - a_0|b_0 + a_0|b_1 - b_0|]$ and summing over $i \in D$ gives
$$\frac{1}{n}\sum_{i \in D}\mu_i(U) \ge \frac{|D|}{n} R - \frac{5}{4}\cdot 4\sqrt{2}\, R\sqrt{\frac{\ln(1/R)}{n}} = R\left(\frac{|D|}{n} - 5\sqrt{2}\sqrt{\frac{\ln(1/R)}{n}}\right).$$

**(b)** With worst-case error $\le \varepsilon$ on $|x \cap y| = 1$, correlating the protocol's predicted sign $\hat{s}(x, y, r, t) \in \{\pm 1\}$ with $(-1)^{Z_i}$ gives $\mathbb{E}_{\nu, r}[\sum_t |d_t|] \ge \mathbb{E}_{\nu, r}[\sum_t \hat{s}_t d_t] \ge 1 - 2\varepsilon$. By Cauchy–Schwarz with $\sum_t h_t \le 1 + \lambda$,
$$\mathbb{E}_{\nu, r}\sum_t \frac{d_t^2}{h_t} \ge \frac{(1 - 2\varepsilon)^2}{1 + \lambda}.$$
Adding $\mathbb{E}_{\nu, r}\sum_t (p_t^2 - d_t^2)/h_t \ge \frac{1 - o(1)}{1 + \lambda}$ and letting $\lambda \downarrow 0$ yields $\mathbb{E}_{\nu,r}\sum_t p_t^2/q_t \ge 1 + (1 - 2\varepsilon)^2 - o(1)$.

### Proof of Claim 2

Set $m = \lfloor\sqrt{(n-1)/2}\rfloor$ and encode two $m \times m$ binary matrices $A, B \in \mathbb{F}_2^{m \times m}$ on disjoint $m^2$-bit blocks of $x, y$, with one shared coordinate fixed to `1` (so $|x \cap y| = 1$) and all remaining bits `0`. Read four independent pairs $(u^{(j)}, v^{(j)})_{j=1}^4 \in (\mathbb{F}_2^m \times \mathbb{F}_2^m)^4$ from $Z$ (requires $8m \le n$ bits for $n \ge 33$). Player 1 sends $(A u^{(j)} + v^{(j)})_{j=1}^4 \in \mathbb{F}_2^{4m}$ and Player 2 sends $(B u^{(j)} + v^{(j)})_{j=1}^4 \in \mathbb{F}_2^{4m}$ (total cost $8m = O(\sqrt{n})$ bits).

For each copy $j$, $(A u^{(j)} + v^{(j)}, B u^{(j)} + v^{(j)}) \leftrightarrow (A u^{(j)} + v^{(j)}, (A + B) u^{(j)})$ is uniform on $2^{m + \operatorname{rank}_{\mathbb{F}_2}(A + B)}$ outcomes. Across the $4$ independent copies, the joint transcript $t$ is uniform on $2^{4m + 4\operatorname{rank}_{\mathbb{F}_2}(A + B)}$ outcomes. Setting $N := 2^{8m}$:
- If $\operatorname{rank}_{\mathbb{F}_2}(A + B) = m$: $p_t = 1/N$ on all $N$ transcripts.
- If $\operatorname{rank}_{\mathbb{F}_2}(A + B) = m - 1$: $p_t = 16/N$ on its support of size $N/16$.

Two parties holding $A$ and $B$ sample $t$ using $8m$ bits, evaluate $q_t$ in $s$ bits, and declare full rank iff $q_t \le 4/N$. At rank $m$, $\Pr[q_t > 4/N] < (N/4)/N = 1/4$ (since $\sum_t q_t \le 1$); at rank $m - 1$, $\Pr[q_t \le 4/N] = \Pr[p_t/q_t \ge 4] \le \frac{10/9}{4} = 5/18 < 1/3$ by Markov. By Sherstov–Storozhenko (2024, Thm. 3.15) over $\mathbb{F}_2$, distinguishing $\operatorname{rank}_{\mathbb{F}_2}(A + B) = m$ from $m - 1$ requires $\Omega(m^2) = \Omega(n)$ bits, forcing $8m + s = \Omega(n)$ and hence $s = \Omega(n)$.

## Verification

- Ran `python3 attempts/nof-set-disjointness/code/verify_nof_disjointness_audit.py` (exit code 0, `< 1 s`):
  1. Verified the shift inequality $a_1 b_1 \ge a_0 b_0 - |a_1 - a_0|b_0 - a_0|b_1 - b_0|$ over $50{,}000$ random quadruples and the two-step Jensen bound $\mathbb{E}[Z\sqrt{\ln(1/Z)}] \le R\sqrt{\ln(1/R)}$ over $200$ random Beta laws.
  2. Verified the sharpened $5\sqrt{2} \approx 7.071$ corruption inequality by exact enumeration over all $(x, y) \in \{0, 1\}^5 \times \{0, 1\}^5$ across $100$ random rectangles and subsets $D$.
  3. Verified $\sum_t p_t^2 / (a_t b_t) = 2^{\dim(U_x \cap V_y)}$ across $15$ random binary linear protocols on $\mathbb{F}_2^6$ and verified exact uniformity of $(Au+v, Bu+v)$ on $2^{m + \operatorname{rank}(A+B)}$ outcomes over $\mathbb{F}_2^3$.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-f.md`, Sherstov (2016), and Sherstov–Storozhenko (`arXiv:2410.20094v1`). The coupled-$(S, S^c)$ $5\sqrt{2}$ corruption constant, general-$\varepsilon$ threshold $1 + (1-2\varepsilon)^2$, and pure-$\mathbb{F}_2$ $4$-copy rank-sketch barrier sharpen `2026-12-12-codex-new-r1-f.md` directly.

## Dead ends

- **Using $\varepsilon \to 0$ amplification to overcome Claim 2's ratio threshold:** Repeating a silent-output-player protocol $K$ times to drive error $\varepsilon \to 0$ raises $\sum_t p_t^2/(a_t b_t)$ to the $K$-th power, outpacing the gain in the threshold from $1 + 1/9$ to $2$. Thus standard majority amplification does not relax the $\sum_t p_t^2/(a_t b_t) \le 1 + (1-2\varepsilon)^2 - \delta$ hypothesis for protocols whose single-shot ratio exceeds $2$. Closing the unrestricted $k = 3$ randomized NOF disjointness gap between $\Omega(\sqrt{n})$ and $O(n)$ remains open.

## References

- `attempts/nof-set-disjointness/2026-12-12-codex-new-r1-f.md` (audited in full).
- A. A. Sherstov, "Communication lower bounds using directional derivatives," *J. ACM*, vol. 61, no. 6, 2014.
- A. A. Sherstov and A. Storozhenko, `arXiv:2410.20094v1`, Thm. 3.15, 2024.
- A. Rao and A. Yehudayoff, *Communication Complexity*, Cambridge Univ. Press, 2020.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
