---
problem: courtade-kumar-multibit-threshold
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We perform an independent adversarial audit of both prior attempts (`2026-12-12-codex-new-r1-c.md` and `2026-12-12-gemini-b1.md`), fully certifying the $k^* \le 7$ Nordstrom–Robinson counterexample in exact rational arithmetic and 50-digit exact-integer-posterior arithmetic as well as every estimate in the uniform high-noise proofs. Pushing the converse frontier, we resolve the unrestricted $k = 3$ high-noise gap left open by both prior attempts: we prove the density-free single-set inequality $\mu \|c(A)\|_2^2 \le \mu + \frac{1}{4}$ for every nonempty $A \subset \{-1, 1\}^n$ (equality iff $A$ is a codimension-$2$ or -$3$ subcube), and lift it to a **dimension-independent uniform high-noise theorem** showing $I(f(X); Y) \le 3(1 - h_2(p))$ for **all unrestricted (not necessarily balanced) $3$-bit quantizers** whenever $0 < 1 - 2p \le 1/4096$. On the upper-bound side, we analyze the Gaussian $n \to \infty$ vector-quantization limit and conduct an expanded $k = 6$ search (including Golay-derived codes, covering-radius-$2$ searches, and intermediate-$p$ FWHT evaluations), raising the best non-subcube $6$-bit code $W_1$ from $5.8125$ to $5.951023$ via a $[12, 6, 4]$ Golay projection without crossing $6$, and formulate a sharp Rademacher stop-loss conjecture for $k = 4$ that would simultaneously settle unrestricted $k = 4$ high-noise optimality and the density-$1/16$ Ahlswede–Katona conjecture.

## Approach

1. **Independent adversarial audit.** We re-derived the Nordstrom–Robinson $(16, 256, 6)$ code from the $\mathbb{Z}_4$-octacode, verified its unique weight distribution $\{0:1, 6:112, 8:30, 10:112, 16:1\}$ and distance invariance, re-computed exact rational $W_1(f_{\mathrm{NR}})$, and replaced float64 FWHT with an **exact integer FWHT** (computing $2^n q^n P(f(X)=m \mid Y=y)$ as exact integers for rational $p = a/q$) combined with 50-digit `Decimal` logarithms. In parallel, we checked every algebraic identity and numerical constant in `2026-12-12-codex-new-r1-c.md`.
2. **Cracking unrestricted $k = 3$ via rescaled Fang–Huang stop-loss and local stability.** Both prior attempts required balancedness ($a_m = 1/8$ or $|a_m - 1/8| \le 1/1024$) at $k = 3$ because Fang–Huang's stop-loss inequality $8\,\mathbb{E}[(|S| - 2)_+] \le v - 1$ is tangent to $\mu v = \mu + \frac{1}{4}$ from *above* when $t = 2$ is held fixed. Our key observation is to take the *variable* threshold $t = \frac{v + 1}{2}$, yielding the single-set condition $\mu(v - 1) \le \mathbb{E}[(|S| - \frac{v+1}{2})_+]$, and to **rescale Fang–Huang's single two-cosine majorant** $(|x| - 2)_+ \le \frac{x^2 - 1}{8} - \frac{1 + \cos(\pi x) - 12\cos(\pi x/2)}{24\pi}$ by $\alpha = \frac{4}{v + 1}$. Remarkably, the quadratic part transforms into the downward-curving identity
   $$\frac{1}{\alpha}\left(\frac{\alpha^2 v - 1}{8}\right) = \frac{1}{4} - \frac{(v - 3)^2}{32(v + 1)} \le \frac{1}{4} \qquad \forall v > 0,$$
   which — combined with a three-line fourth-moment bound for $v \ge 3 + \sqrt{3}$, a parity/concavity analysis of the cosine product for $v \in [2.10, 4.74]$, and Fourier rounding plus local comparison near codimension-$2$ subcubes for $v \in (2, 2.10]$ — proves $\mu v \le \mu + \frac{1}{4}$ for *all* densities $\mu \in (0, 1]$ with quantitative stability away from codimension-$2$ and -$3$ subcubes. Plugging this quantitative deficit into the noisy-entropy local comparison of `2026-12-12-codex-new-r1-c.md` upgrades Claim 2 of that attempt to all unrestricted $3$-bit quantizers on $0 < r \le 1/4096$.
3. **Pushing $k \le 6$ and Gaussian limits.** By the CLT, any $2^k$-cell Voronoi partition of $\mathbb{R}^d$ under $\mathcal{N}(0, I_d)$ lifts to hypercube quantizers with $W_1 \to W_1^{\mathcal{G}} = \mathbb{E}[\|\mathbb{E}[Z \mid f(Z)]\|_2^2]$. We tested Gaussian vector quantizers (regular simplex, origin+simplex, unconstrained Lloyd–Max in $\mathbb{R}^d$) alongside an expanded catalog of linear and nonlinear $6$-bit hypercube codes ($n = 10 \dots 18$) with Lloyd/Hartigan–Wong refinement and exact FWHT sweeps over $p \in (0, 1/2)$.

## Claims

Use the notation of both prior attempts: $r = \rho = 1 - 2p \in (0, 1)$, $C = (\ln 2)(1 - h_2(p))$ (capacity in nats), $T = T_r$ the $\mathsf{BSC}(p)$ operator, $a = \mu = \Pr(A) = |A|/2^n$, $c(A) = \mathbb{E}[X \mid X \in A] \in [-1, 1]^n$, $v = \|c(A)\|_2^2$, $J(A) = \mathbb{E}[T\mathbf{1}_A \ln(T\mathbf{1}_A / a)]$ (in nats, $0$ for $A = \emptyset$), and $W_1(f) = \sum_{m : \mu_m > 0} \mu_m \|c(A_m)\|_2^2$.

1. **[proved]** **Independent certification of prior attempts (`2026-12-12-gemini-b1.md` and `2026-12-12-codex-new-r1-c.md`).**
   - The $k^* \le 7$ counterexample $f_{\mathrm{NR}} : \{-1, 1\}^{14} \to \{-1, 1\}^7$ from `2026-12-12-gemini-b1.md` is independently verified: the constructed $(16, 256, 6)$ code is distance-invariant with weight enumerator $\{0:1, 6:112, 8:30, 10:112, 16:1\}$ (the unique Nordstrom–Robinson code), the punctured-shortened $(14, 128, 5)$ code produces exact rational $W_1(f_{\mathrm{NR}}) = \frac{620557597358746804348866732545}{88396641372298783362027757568} > 7$, and exact-integer-posterior 50-digit `Decimal` evaluation certifies $I(f_{\mathrm{NR}}(X); Y) > 7(1 - h_2(p))$ at $p = 2/5, 9/20, 49/100$. Greedy balancing after Hartigan–Wong yields a strictly balanced $7$-bit quantizer $f_{\mathrm{bal}}'$ (all $128$ cells of size $128$) with slightly larger exact $W_1(f_{\mathrm{bal}}') = \frac{1846761}{262144} = 7 + \frac{11753}{262144} \approx 7.044834 > 7$, beating $7$-dictators by $+2.9581 \times 10^{-4}$ bits at $p = 7/20$.
   - Every algebraic identity and numerical inequality in `2026-12-12-codex-new-r1-c.md` (Claims 1 and 2, Eqs. (1)–(2)) is verified with strict margin.
2. **[proved]** **Density-free single-set level-1 Fourier inequality and unrestricted $k = 3$ high-noise optimality.** Every nonempty subset $A \subset \{-1, 1\}^n$ ($n \ge 1$) of measure $\mu = |A|/2^n \in (0, 1]$ satisfies
   $$\mu \|c(A)\|_2^2 \le \mu + \frac{1}{4},$$
   with equality if and only if $A$ is a subcube of codimension $2$ ($\mu = 1/4$) or codimension $3$ ($\mu = 1/8$). Consequently, every (not necessarily balanced) $3$-bit quantizer $f : \{-1, 1\}^n \to \{-1, 1\}^3$ satisfies
   $$W_1(f) \le 3,$$
   with equality if and only if $f$ partitions $\{-1, 1\}^n$ into $8$ codimension-$3$ subcubes.
3. **[proved]** **Dimension-independent uniform high-noise optimality for all unrestricted $3$-bit quantizers.** For all $0 < r \le \frac{1}{4096}$ (equivalently $p \in [\frac{4095}{8192}, \frac{1}{2})$), every $n \ge 1$, and every subset $A \subset \{-1, 1\}^n$ of arbitrary density $a = \Pr(A) \in [0, 1]$,
   $$J(A) \le \left(a + \frac{1}{4}\right) C,$$
   with equality if and only if $A$ is a subcube of codimension $2$ or $3$. Consequently, for all $n \ge 3$, all $p \in [\frac{4095}{8192}, \frac{1}{2})$, and every unrestricted $3$-bit quantizer $f : \{-1, 1\}^n \to \{-1, 1\}^3$,
   $$I(f(X); Y) \le 3\,(1 - h_2(p)),$$
   with equality if and only if $f$ partitions $\{-1, 1\}^n$ into $8$ codimension-$3$ subcubes.
4. **[proved]** **Gaussian vector-quantization rate-distortion barrier.** For $Z \sim \mathcal{N}(0, I_d)$ and any measurable $M = 2^k$-cell quantizer $f : \mathbb{R}^d \to [2^k]$, the CLT-achievable level-1 weight $W_1^{\mathcal{G}}(f) = \mathbb{E}[\|\mathbb{E}[Z \mid f(Z)]\|_2^2]$ satisfies
   $$W_1^{\mathcal{G}}(f) \le \min\!\left(d\,(1 - 2^{-2k/d}),\ 2^k \left[\phi\big(\Phi^{-1}(1 - 2^{-k})\big)\right]^2 \cdot 2^k\right) = \min\!\left(d\,(1 - 2^{-2k/d}),\ \frac{I_{\mathcal{G}}(2^{-k})^2}{2^{-k}}\right).$$
   In particular, no Gaussian partition in dimension $d \le 2k$ can exceed $W_1^{\mathcal{G}} = k$, and no Gaussian partition in *any* dimension $d \ge 1$ with $k \le 4$ ($M \le 16$) can exceed $W_1^{\mathcal{G}} = 3.872013 < 4$.
5. **[conjectural]** **Sharp Rademacher stop-loss hierarchy for $k = 3$ and $k = 4$.** For every $n \ge 1$ and every $m \in \mathbb{R}^n$ with $v = \|m\|_2^2$ and $S = \sum_{i=1}^n m_i X_i$:
   $$\mathbb{E}\!\left[\left(S - \frac{v + 1}{2}\right)_+\right] \le \frac{1}{8} \qquad \text{and} \qquad \mathbb{E}\!\left[\left(S - \frac{v + 2}{2}\right)_+\right] \le \frac{1}{16},$$
   with equality only when $m$ has $2$ or $3$ (resp. $3$ or $4$) coordinates in $\{\pm 1\}$ and all others $0$. The first inequality is proved for $m \in [-1, 1]^n, v \ge 2.10$ inside Claim 2; the second implies $\mu \|c(A)\|_2^2 \le 2\mu + \frac{1}{8}$ for all $A \subset \{-1, 1\}^n$, which would simultaneously settle both the open density-$1/16$ Ahlswede–Katona / Yu (2025) conjecture and unrestricted $k = 4$ high-noise optimality ($W_1(f) \le 4$). The hierarchy stops sharply at $k = 4$: for $k = 5$, $\sup_{\sigma > 0} \mathbb{E}[(\sigma G - \frac{\sigma^2 + 3}{2})_+] \approx 0.032880 > \frac{1}{32}$.
6. **[heuristic]** **Expanded $k = 6$ search and new best non-subcube $6$-bit code quantizer ($W_1 = 5.951023$).** Evaluating Golay-derived codes ($[14..18, 6, d]$), Nordstrom–Robinson-derived codes ($(12..14, 64, d)$), BCH $[14, 6, 5]$ and $[15, 6, 6]$, random covering codes, unconstrained Gaussian Lloyd–Max in $\mathbb{R}^d$ ($d \le 63$), and exact FWHT sweeps over $p \in (0, 1/2)$ found no $6$-bit quantizer exceeding $6(1 - h_2(p))$. However, projecting shortened extended Golay $[24, 12, 8] \to [15, 6, 5]$ onto its $12$ active Lloyd coordinates produces a linear $[12, 6, 4]$ code with only $1$ uncovered syndrome out of $64$ ($64$ distance-$3$ vertices out of $4096$) whose Hartigan–Wong refinement reaches $W_1 = 5.951023$ (all centroids having $\max_i |c_i| < 0.80$, with individual cells reaching $\|c\|^2 = 6.0428 > 6$), improving the best non-subcube $6$-bit code from $5.8125$ (`2026-12-12-gemini-b1.md`) to $5.951023$.

## Details

### Novelty check

We checked `problems/courtade-kumar-multibit-threshold.md`, both prior attempts (`2026-12-12-codex-new-r1-c.md`, `2026-12-12-gemini-b1.md`), and the cited primary sources: Mahdavifar and Beirami (arXiv:2609.26444, 2026), Fang and Huang (arXiv:2610.40486, Oct. 2026), Yu (arXiv:2504.02593, 2025), and Samorodnitsky (2016). Fang and Huang (2026) prove the sharp level-1 bound $\|c(A)\|_2^2 \le 3$ at the *fixed* density $\mu = 1/8$, and `2026-12-12-codex-new-r1-c.md` extends this to a uniform noisy-entropy bound only for nearly balanced cells $|a - 1/8| \le 1/1024$. Both `2026-12-12-codex-new-r1-c.md` and `2026-12-12-gemini-b1.md` (Dead End 4) explicitly identify unrestricted (unbalanced) $k = 3$ quantizers as open even in the $p \to 1/2$ limit. To our knowledge, both the density-free single-set theorem $\mu \|c(A)\|_2^2 \le \mu + \frac{1}{4}$ (Claim 2) and the uniform high-noise theorem for all unrestricted $3$-bit quantizers (Claim 3) are new, as is the rescaled Fang–Huang identity $\frac{1}{\alpha}\frac{\alpha^2 v - 1}{8} = \frac{1}{4} - \frac{(v-3)^2}{32(v+1)}$ at $\alpha = \frac{4}{v+1}$.

---

### Details for Claim 1 (Adversarial audit of prior attempts)

#### Audit of `2026-12-12-gemini-b1.md`

We independently re-implemented the $\mathbb{Z}_4$-octacode construction, verified $g(x)(x^4 + 2x^3 + 3x^2 + x + 1) \equiv x^7 - 1 \pmod 4$, checked that the Gray image $\mathcal{N}_{16}$ has exact weight enumerator $\{0:1, 6:112, 8:30, 10:112, 16:1\}$ and identical distance distribution from multiple codewords (certifying uniqueness of Nordstrom–Robinson), verified the punctured-shortened $(14, 128, 5)$ distance histogram $\{0:128, 1:1792, 2:11648, 3:2688, 4:128\}$ with tie multiplicities $4$ (at $d=3$) and $14$ (at $d=4$), and independently confirmed the exact rational value
$$W_1(f_{\mathrm{NR}}) = \frac{620557597358746804348866732545}{88396641372298783362027757568} = 7 + \frac{1781107752655320814672429569}{88396641372298783362027757568}.$$
To eliminate float64 FWHT accumulation error at finite rational $p = a/q$ ($\rho = (q - 2a)/q$), observe that $(T_\rho \mathbf{1}_{A_m})(y) \cdot 2^n q^n$ is an **exact integer** obtainable by two integer Walsh–Hadamard transforms with integer multipliers $(q - 2a)^w q^{n-w}$. Cross-checking the exact rational posterior at $(y = 137, m = 0, p = 9/20)$ against direct summation $\sum_{x \in A_m} p^{d_H(x,y)}(1-p)^{n - d_H(x,y)}$ gave an exact `Fraction` match. Evaluating $I(f_{\mathrm{NR}}(X); Y)$ with 50-digit `Decimal` logarithms confirms:
- $p = 4/10$: $I = 0.203397764747627$, $7(1 - h_2) = 0.203345838817320$, excess $+5.192593030759 \times 10^{-5}$ (note a harmless $1.1 \times 10^{-10}$ float64 summation drift in `gemini-b1.md`'s reported $+5.192582 \times 10^{-5}$);
- $p = 9/20$: $I = 0.050691333979786$, $7(1 - h_2) = 0.050578822085342$, excess $+1.125118944436 \times 10^{-4}$;
- $p = 49/100$: $I = 0.002025669117689$, $7(1 - h_2) = 0.002019907730331$, excess $+5.761387358731 \times 10^{-6}$.

Deterministic Hartigan–Wong refinement converged in $14$ passes to exact $W_1 = \frac{6525958079660185909773}{926014062855225344000}$ (matching `gemini-b1.md` to the last digit), and our greedy balancing tie-break produced an all-$128$-cell balanced quantizer $f_{\mathrm{bal}}'$ with exact $W_1(f_{\mathrm{bal}}') = \frac{1846761}{262144} \approx 7.0448341370$ (beating $7$-dictators by $+2.958127051431 \times 10^{-4}$ bits at $p = 7/20$ in 50-digit exact-integer-posterior arithmetic).

#### Audit of `2026-12-12-codex-new-r1-c.md`

We verified every algebraic step and numerical bound:
- **Eq. (1):** For $a \ge 1/10, r \le 1/64$, $\|Z\|_4/(r\sqrt{a}) \le 3^{1/4}/\sqrt{2} + 3/64 = 0.9775 < 1$; $|\mathbb{E} Z^3|/(r^4 a^{3/2}) \le \frac{3\sqrt{3}}{2} + \frac{27}{64\sqrt{2}} + \frac{27}{4096} = 2.903 < 3$; the integral remainder $(1+t)\ln(1+t) - t \le \frac{t^2}{2} - \frac{t^3}{6} + \frac{t^4}{3}$ holds for all $t \ge -1$ since $1 + st \ge 1 - s$; and the error coefficient is $\frac{1}{2} + \frac{\sqrt{10}}{2} + \frac{10}{3} = 5.414 < 6$.
- **Eq. (2) and Local Comparison:** The identity $J(A) - J(B) = \mathbb{E}[H \, T\ln(Q/b)] + a D(P/a \| Q/b)$, the linear-term bounds ($-r^2 d/2$ for $j = 1, 2$ and $C(a - b) - r^2 d$ for $j = 3$), and Eq. (2)'s upper bounds ($0.4192 < 0.44$ for $j = 2, d \le 0.018 a$; $0.7967 < 0.9$ for $j = 3, d \le 0.03 a$) all hold with margin.
- **Claim 1:** Note that $\|L\|_2 \le 1$ holds universally (even for $a > 1/2$) because $|G| \le 1 \implies \|L\|_2^2 \le \mathbb{E}[G^2] \le 1$, so $\|R\|_2 \le 1 + \sqrt{1.25 \cdot 0.016} = 1.1414 < \sqrt{1.5} = 1.2247$. All constants check out.
- **Claim 2:** We independently verified Fang–Huang's pointwise majorant $(|x| - 2)_+ \le \frac{x^2 - 1}{8} - \frac{1 + \cos(\pi x) - 12\cos(\pi x/2)}{24\pi}$, the exact algebraic identity $(32a - 1) - (16a - 1)(1 + \frac{1/4 - 12r^2}{a}) = \frac{(8a - 1)^2}{4a} + \frac{(16a - 1)12r^2}{a}$, and every numerical constant ($v \ge 2.9841 > 2.983$, $\Delta \le 0.00462 < 0.006$, $12 P_0 \le 0.3022 < 1/3$, $Q_0 \le -0.6932 < -0.65$, $q > 0.8662 > 0.86$, $v \le 3.0159 < 3.02$, and the union bound $\Pr(A \triangle B) = (b - a) + 2\Pr(A \setminus B) \le |a - 1/8| + a \sum_{i \in J}(1 - |m_i|)$). No errors were found.

---

### Proof of Claim 2 (Density-free single-set inequality $\mu \|c(A)\|_2^2 \le \mu + \frac{1}{4}$ and unrestricted $k = 3$ high-noise optimality)

Let $A \subset \{-1, 1\}^n$ be nonempty with $\mu = |A|/2^n \in (0, 1]$, centroid $m = c(A) \in [-1, 1]^n$, and $v = \|m\|_2^2 = \sum_{i=1}^n m_i^2$. We must prove
$$\mu(v - 1) \le \frac{1}{4},$$
with equality if and only if $A$ is a subcube of codimension $2$ or $3$. We partition into four regions of $(\mu, v)$.

#### Region I: $\mu \ge 1/4$ or $v \le 2$

By the elementary Rademacher Cauchy–Schwarz inequality (`2026-12-12-gemini-b1.md`, Claim 3), $\mu v \le \frac{1}{2}$, with equality iff $A$ is a subcube of codimension $1$ ($\mu = 1/2$) or $2$ ($\mu = 1/4$).
- If $\mu \ge 1/4$, then $\mu v \le \frac{1}{2} \le \mu + \frac{1}{4}$, with equality iff $\mu = 1/4$ and $\mu v = 1/2$, i.e. $A$ is a codimension-$2$ subcube.
- If $\mu < 1/4$ and $v \le 2$, then $\mu(v - 1) \le \mu < \frac{1}{4}$ (strict inequality).

Henceforth assume $\mu < 1/4$ and $v > 2$.

#### Region IV: $v \ge 3 + \sqrt{3} \approx 4.73205$

Let $S = \langle m, X \rangle = \sum_{i=1}^n m_i X_i$ on uniform $X \in \{-1, 1\}^n$. Since $v > 0$, we have $\sum_{i=1}^n m_i^4 > 0$, so
$$\mathbb{E}[S^4] = 3\left(\sum_{i=1}^n m_i^2\right)^2 - 2\sum_{i=1}^n m_i^4 < 3 v^2.$$
By symmetry ($-S \stackrel{d}{=} S$), $\mathbb{E}[S_+^4] = \frac{1}{2}\mathbb{E}[S^4] < \frac{3}{2} v^2$. By Hölder's inequality,
$$\mu v = \mathbb{E}[S \mathbf{1}_A] \le \mathbb{E}[S_+ \mathbf{1}_A] \le \mathbb{E}[S_+^4]^{1/4}\,\mu^{3/4} < \left(\frac{3}{2}\right)^{1/4} v^{1/2}\,\mu^{3/4},$$
which rearranges to $\mu v^2 < \frac{3}{2}$. Therefore, for all $v \ge 3 + \sqrt{3}$,
$$\mu(v - 1) < \frac{3(v - 1)}{2 v^2} = \frac{1}{4} - \frac{v^2 - 6v + 6}{4 v^2} \le \frac{1}{4}.$$

#### Region II: $v \in (2, 2.10]$ (Fourier rounding and local comparison around codimension-$2$ subcubes)

Suppose for contradiction that $\mu(v - 1) \ge \frac{1}{4}$ for some $v \in (2, 2.10]$ (with $\mu < 1/4$). Then $\mu \ge \frac{1}{4(v - 1)} \ge \frac{1}{4.40} > 0.2272$, and from $\mu v \le \frac{1}{2}$ we have $\mu \le \frac{1}{2v}$. Also
$$2\mu v = 2\mu(v - 1) + 2\mu \ge \frac{1}{2} + \frac{1}{2(v - 1)} = \frac{v}{2(v - 1)},$$
so $1 - 2\mu v \le \frac{v - 2}{2(v - 1)}$. Let $G(x) = \mathbf{1}_A(x) - \mathbf{1}_A(-x) \in \{-1, 0, 1\}$, $u = \Pr(A \cap (-A))$, and $L(x) = 2\mu \langle m, x \rangle$ be the degree-$1$ Walsh projection of $G$. Then $\|L\|_2^2 = 4\mu^2 v \le 2\mu < \frac{1}{2}$ and
$$e := 2\mu - 4\mu^2 v = 2\mu(1 - 2\mu v) \le \frac{v - 2}{2 v(v - 1)} \le \frac{0.10}{2(2.10)(1.10)} = \frac{1}{46.2} < 0.02165,$$
where the monotonicity of $\frac{v-2}{v(v-1)}$ on $[2, 2 + \sqrt{2}]$ gives the maximum at $v = 2.10$. Note $\|G - L\|_2^2 = e - 2u$.

Round each coefficient $\widehat{L}_i = 2\mu m_i$ to the nearest half-integer to form $R(x) = \sum_i \widehat{R}_i x_i$. Since $G(x) \in \mathbb{Z}$, $1 - \cos(2\pi L) = 1 - \cos(2\pi(L - G)) \le 2\pi^2(L - G)^2$, and $|\cos t| \le e^{-\operatorname{dist}(t, \pi\mathbb{Z})^2/2}$, taking expectations gives
$$1 - 2\pi^2 e \le \mathbb{E}[\cos(2\pi L)] = \prod_{i=1}^n \cos(2\pi \widehat{L}_i) \le \exp(-2\pi^2 \|L - R\|_2^2).$$
Here $x_{\max} := 2\pi^2(0.02165) = 0.42736 < 1$, and by convexity $-\ln(1 - x)/x \le -\ln(1 - 0.42736)/0.42736 = 1.3045$ on $(0, 0.42736]$, yielding $\|L - R\|_2^2 \le 1.3045\,e$. Since $1 - 2\pi^2 e > 0$, the product $\prod_i \cos(2\pi \widehat{L}_i)$ is strictly positive, so an even number of rounded coefficients $\widehat{R}_i$ are non-integer half-integers (each having $\cos(2\pi \widehat{L}_i) < 0$). Moreover,
$$\|R\|_2 \le \|L\|_2 + \|L - R\|_2 < \frac{1}{\sqrt{2}} + \sqrt{1.3045 \cdot 0.02165} = 0.8752 < 1,$$
while $\|L\|_2 = \sqrt{2\mu \cdot 2\mu v} \ge \sqrt{2(0.2272)(2.10/2.20)} = 0.658 > 0.1681 \ge \|L - R\|_2$ excludes $R = 0$. The bound $\|R\|_2 < 1$ excludes any nonzero integer coordinate ($\|R\|_2 \ge 1$) and any four or more half-integer coordinates ($\|R\|_2 \ge 1$). Therefore $R$ has **exact** form $R(x) = \frac{1}{2}(\sigma_1 x_{i_1} + \sigma_2 x_{i_2})$ for two distinct coordinates $i_1, i_2$ and signs $\sigma_1, \sigma_2 \in \{\pm 1\}$.

After coordinate symmetries, let $B = \{R = 1\} = \{x_1 = 1, x_2 = 1\}$ (measure $1/4$). By orthogonality $\|G - R\|_2^2 = \|G - L\|_2^2 + \|L - R\|_2^2 \le (1 + 1.3045)e - 2u$. Because $\mathbf{1}_A = \mathbf{1}_{\{G = 1\}} + \mathbf{1}_{A \cap (-A)}$ and sign reversal maps $\{G = 1\} \triangle B$ disjointly to $\{G = -1\} \triangle (-B)$ where $|G - R| \ge 1$, we obtain
$$d := \Pr(A \triangle B) \le u + \frac{1}{2}\|G - R\|_2^2 \le \frac{1 + 1.3045}{2} e \le 0.02495.$$
Note $d > 0$ because $A = B$ would give $v = 2 \notin (2, 2.10]$.

Now perform a direct local comparison around $B$. Write $d_1 = \Pr(B \setminus A)$, $p_{+-} = \Pr(A \cap \{x_1 = 1, x_2 = -1\})$, $p_{-+} = \Pr(A \cap \{x_1 = -1, x_2 = 1\})$, $p_{--} = \Pr(A \cap \{x_1 = -1, x_2 = -1\})$, and $d_2 = p_{+-} + p_{-+} + p_{--} = \Pr(A \setminus B)$, so $d = d_1 + d_2$ and $\mu = \frac{1}{4} + d_2 - d_1$. Let $s_i = \mathbb{E}[\mathbf{1}_A X_i] = \mu m_i$. For $i = 1, 2$:
$$s_1 = \frac{1}{4} - d_1 - p_{--} + (p_{+-} - p_{-+}), \qquad s_2 = \frac{1}{4} - d_1 - p_{--} - (p_{+-} - p_{-+}),$$
so by the parallelogram law,
$$s_1^2 + s_2^2 = 2\left(\frac{1}{4} - d_1 - p_{--}\right)^2 + 2(p_{+-} - p_{-+})^2 = \frac{1}{8} - d_1 - p_{--} + 2(d_1 + p_{--})^2 + 2(p_{+-} - p_{-+})^2.$$
Meanwhile $\mu(\mu + \frac{1}{4}) = (\frac{1}{4} + d_2 - d_1)(\frac{1}{2} + d_2 - d_1) = \frac{1}{8} + \frac{3}{4}(d_2 - d_1) + (d_2 - d_1)^2$. Using $|p_{+-} - p_{-+}| \le d_2 - p_{--}$ and expanding $2(d_1 + p_{--})^2 + 2(d_2 - p_{--})^2 - (d_2 - d_1)^2 = (d_1 + d_2)^2 + 4 p_{--}(d_1 - d_2 + p_{--})$, we get
$$(s_1^2 + s_2^2) - \mu\left(\mu + \frac{1}{4}\right) \le -\frac{1}{4} d_1 - \frac{3}{4} d_2 - p_{--}\big(1 - 4(d_1 + p_{--})\big) + d^2 \le -\frac{1}{4} d + d^2,$$
since $d_1 + p_{--} \le d < 1/4$. For the free coordinates $i \ge 3$, $s_i = \mathbb{E}[H X_i]$ where $H = \mathbf{1}_A - \mathbf{1}_B$ satisfies $|H| = \mathbf{1}_{A \triangle B}$. For any unit vector $u$ supported on $\{i \ge 3\}$ and $U = \sum_{i \ge 3} u_i X_i$, Jensen's inequality on $E = A \triangle B$ gives, for any $t > 0$,
$$e^{t\,\mathbb{E}[|U| \mid E]} \le \mathbb{E}[e^{t|U|} \mid E] \le \frac{1}{d}\,\mathbb{E}[e^{tU} + e^{-tU}] = \frac{2}{d}\prod_{i \ge 3}\cosh(t u_i) \le \frac{2}{d} e^{t^2/2},$$
and optimizing at $t = \sqrt{2\ln(2/d)}$ gives $\mathbb{E}[H U] \le d\sqrt{2\ln(2/d)}$, whence $\sum_{i \ge 3} s_i^2 \le 2 d^2 \ln(2/d)$. Summing over all $n$ coordinates yields
$$\mu^2 v - \mu\left(\mu + \frac{1}{4}\right) \le -d\left[\frac{1}{4} - d\big(1 + 2\ln(2/d)\big)\right].$$
Since $d \mapsto d(1 + 2\ln(2/d))$ is strictly increasing on $(0, 2/e^{1/2})$ and evaluates at $d = 0.02495$ to $0.2437 < 0.25$, we get $\mu^2 v < \mu(\mu + \frac{1}{4})$, contradicting $\mu(v - 1) \ge \frac{1}{4}$. Thus $\mu(v - 1) < \frac{1}{4}$ strictly on Region II.

#### Region III: $v \in [2.10, 4.74]$ (Rescaled Fang–Huang two-cosine majorant)

For $S = \langle m, X \rangle$ with $\mathbb{E}[S \mathbf{1}_A] = \mu v$ and threshold $t = \frac{v + 1}{2}$, symmetry ($-S \stackrel{d}{=} S$) gives
$$\mu(v - 1) = 2\mu\left(v - \frac{v + 1}{2}\right) = 2\,\mathbb{E}\!\left[\left(S - \frac{v + 1}{2}\right)\mathbf{1}_A\right] \le 2\,\mathbb{E}\!\left[\left(S - \frac{v + 1}{2}\right)_+\right] = \mathbb{E}\!\left[\left(|S| - \frac{v + 1}{2}\right)_+\right].$$
Recall Fang and Huang's (2026) pointwise cosine majorant (which we independently verify in the script below):
$$(|x| - 2)_+ \le \frac{x^2 - 1}{8} - \frac{1 + \cos(\pi x) - 12\cos(\pi x / 2)}{24\pi} \qquad \forall x \in \mathbb{R}.$$
Set $\alpha := \frac{4}{v + 1} > 0$, $w := \alpha m \in [-\alpha, \alpha]^n$, and $v_s := \|w\|_2^2 = \frac{16 v}{(v + 1)^2}$. Applying the majorant at $x = \alpha S = \langle w, X \rangle$, dividing by $\alpha$ (so $2/\alpha = \frac{v+1}{2}$), and taking expectations gives
$$\mathbb{E}\!\left[\left(|S| - \frac{v + 1}{2}\right)_+\right] \le \frac{1}{\alpha}\left(\frac{\alpha^2 v - 1}{8} - \frac{\Delta(w)}{24\pi}\right) = \frac{1}{4} - \frac{(v - 3)^2}{32(v + 1)} - \frac{v + 1}{96\pi}\,\Delta(w),$$
where $\Delta(w) := 1 + Q(w) - 12 P(w)$ with $P(w) = \prod_{i=1}^n \cos(\frac{\pi}{2} w_i)$ and $Q(w) = \prod_{i=1}^n \cos(\pi w_i)$. Notice the remarkable identity
$$\frac{1}{\alpha}\frac{\alpha^2 v - 1}{8} = \frac{v}{2(v+1)} - \frac{v+1}{32} = \frac{1}{4} - \frac{(v - 3)^2}{32(v + 1)}.$$
It therefore suffices to prove that the margin
$$M(v, w) := \frac{(v - 3)^2}{32(v + 1)} + \frac{v + 1}{96\pi}\,\Delta(w)$$
is strictly positive for all $v \in [2.10, 4.74] \setminus \{3\}$ and all $w \in [-\alpha, \alpha]^n$ with $\|w\|_2^2 = v_s$, and nonnegative at $v = 3$ with equality only when $w$ has $3$ coordinates in $\{\pm 1\}$ and all others $0$. We split into two subregions.

**Subregion IIIa: $v \in [2.22, 4.74]$ (Un-split five-line AM–GM bound).**
For any $t \in [0, \alpha]$, note that $\alpha \le \frac{4}{3.22} < 1.2423 < 4/3$. On $[0, 1]$, $\cos(\frac{\pi}{2} t) \le e^{-\frac{\pi^2}{8} t^2}$; on $(1, \alpha]$, $-\ln(-\cos(\frac{\pi}{2} t))/t^2 = -\ln(\sin(\frac{\pi}{2}(t - 1)))/t^2$ is strictly decreasing in $t$ (positive decreasing numerator divided by increasing $t^2$), so its minimum on $(1, \alpha]$ is attained at $t = \alpha$. Setting
$$\kappa(\alpha) := \begin{cases} \pi^2/8, & \alpha \le 1, \\ \min\!\big(\pi^2/8,\ -\ln(\sin(\frac{\pi}{2}(\alpha - 1)))/\alpha^2\big), & \alpha \in (1, 4/3], \end{cases}$$
we have $|\cos(\frac{\pi}{2} t)| \le e^{-\kappa(\alpha) t^2}$ for all $|t| \le \alpha$, hence $|P(w)| \le p_{\mathrm{ub}} := e^{-\kappa(\alpha) v_s}$ in **every dimension $n \ge 1$**. Now lower-bound $\Delta(w) = 1 + Q - 12 P$ by cases on $Q$:
1. If $Q \ge 0$: $\Delta \ge 1 - 12 p_{\mathrm{ub}}$.
2. If $Q < 0$, let $r \ge 1$ be the odd number of indices with $\cos(\pi w_i) < 0$ (since $|w_i| \le \alpha < 3/2$, this is exactly $|w_i| > 1/2$).
   - If $r = 1$: for the remaining indices $i \ge 2$, $|w_i| \le 1/2$, so $\cos(\pi w_i) \le e^{-\frac{\pi^2}{2} w_i^2}$, while $\sum_{i \ge 2} w_i^2 \ge v_s - \alpha^2$. Thus $|Q| \le e^{-\frac{\pi^2}{2}\max(0, v_s - \alpha^2)}$, giving $\Delta \ge 1 - e^{-\frac{\pi^2}{2}\max(0, v_s - \alpha^2)} - 12 p_{\mathrm{ub}}$.
   - If $r \ge 3$ (odd): for these $r$ indices, put $q_i := -\cos(\pi w_i) = 1 - 2\cos^2(\frac{\pi}{2} w_i) \in (0, 1]$ and let $\bar{q} := (\prod_{i=1}^r q_i)^{1/r} \in (0, 1]$. Even if some $\cos(\frac{\pi}{2} w_i) < 0$, we still have $|\cos(\frac{\pi}{2} w_i)| = \sqrt{(1 - q_i)/2}$ identically. Hence $|Q| \le \bar{q}^r \le \bar{q}^3$ and by AM–GM,
     $$|P| \le \prod_{i=1}^r \sqrt{\frac{1 - q_i}{2}} \le \left(\frac{1 - \bar{q}}{2}\right)^{r/2} \le \left(\frac{1 - \bar{q}}{2}\right)^{3/2}.$$
     Combining with $|P| \le p_{\mathrm{ub}}$ yields
     $$\Delta \ge \min_{q \in [0, 1]} \left[(1 - q^3) - 12\min\!\left(p_{\mathrm{ub}},\ \left(\frac{1 - q}{2}\right)^{3/2}\right)\right].$$
     This 1D minimum is evaluated in closed form: the piecewise function is decreasing on $[0, q^*]$ where $q^* = \max(0, 1 - 2 p_{\mathrm{ub}}^{2/3})$, and on $[q^*, 1]$ its derivative $-3q^2 + \frac{9}{\sqrt{2}}\sqrt{1-q}$ vanishes at the unique root $q_{\mathrm{crit}} \approx 0.77985$ of $2q^4 + 9q - 9 = 0$, so the exact minimum over $[0, 1]$ is achieved at $\{q^*, q_{\mathrm{crit}}, 1\}$.

Evaluating this closed-form bound on monotone interval boxes (script in Verification) certifies:
- on $[2.986, 3.014]$: $\Delta(w) \ge 0$ identically (with $\Delta = 0$ at $v = 3$ iff $r = 3$, $\bar{q} = 1$, i.e. three coordinates $|m_i| = 1$ and all others $0$, forcing $A$ to be a codimension-$3$ subcube since $\mu = 1/8$);
- on $[2.22, 2.986]$: $M(v, w) \ge 1.536 \times 10^{-6} > 0$;
- on $[3.014, 4.74]$: $M(v, w) \ge 1.523 \times 10^{-6} > 0$.

**Subregion IIIb: $v \in [2.10, 2.22]$ (Parity split on $k_-$ and concave 1D reduction).**
Here $\alpha = \frac{4}{v+1} \in [1.2422, 1.29032] \subset (1, 4/3)$ and $v_s = \frac{16v}{(v+1)^2} \in [3.4257, 3.4964]$. Let $k_- := |\{i : |w_i| > 1\}|$.
- $k_- \ge 4$ is impossible for *every* $v > 1$: $|w_i| > 1 \iff |m_i| > \frac{v+1}{4}$, so $k_- \ge 4$ implies $v > 4(\frac{v+1}{4})^2 = v + \frac{(v-1)^2}{4}$, contradiction.
- If $k_- \in \{1, 3\}$: since $\alpha < 3$, $\cos(\frac{\pi}{2} w_i) < 0$ iff $|w_i| > 1$, so $P(w) \le 0$ and $\Delta(w) \ge 1 + Q(w) \ge 0$, whence $M(v, w) \ge \frac{(v-3)^2}{32(v+1)} > 0.0058$.
- If $k_- = 0$: every $|w_i| \le 1$, so $P \le e^{-\frac{\pi^2}{8} v_s} \le e^{-\frac{\pi^2}{8}(3.4257)} = 0.01461$, i.e. $12 P \le 0.1753$. Then $Q \ge 0 \implies \Delta > 0.82$; $r = 1 \implies \sum_{i \ge 2} w_i^2 \ge 2.425 \implies |Q| < 10^{-5} \implies \Delta > 0.82$; and $r \ge 3$ gives $1 - \bar{q}^3 \ge 1 - 0.75^3 = 0.578 > 0.1753$ if $\bar{q} \le 0.75$, while $(1 - \bar{q}^3) - 3\sqrt{2}(1 - \bar{q})^{3/2} = (1 - \bar{q})(1 + \bar{q} + \bar{q}^2 - 3\sqrt{2}\sqrt{1 - \bar{q}}) > 0$ if $\bar{q} > 0.75$. Thus $\Delta(w) \ge 0$ and $M(v, w) > 0.0058$.
- If $k_- = 2$: relabeling so $1 < w_1, w_2 \le \alpha$ and $|w_i| \le 1$ for $i \ge 3$, let $v_{\mathrm{rem}} := \sum_{i \ge 3} w_i^2 = v_s - w_1^2 - w_2^2 \in [v_s - 2\alpha^2, v_s - 2]$, $c_j := -\cos(\frac{\pi}{2} w_j) = \sin(\frac{\pi}{2}(w_j - 1)) > 0$, and $q_j := -\cos(\pi w_j) = \cos(\pi(w_j - 1)) \in (0, 1)$ ($j = 1, 2$). Then $P = c_1 c_2 P_{\mathrm{rem}}$ with $0 \le P_{\mathrm{rem}} \le e^{-\frac{\pi^2}{8} v_{\mathrm{rem}}}$, and $Q = q_1 q_2 Q_{\mathrm{rem}}$ where $Q_{\mathrm{rem}} = \prod_{i \ge 3} \cos(\pi w_i)$. We apply three elementary calculus facts:
  1. $f(u) := \ln\sin(\frac{\pi}{2}(\sqrt{u} - 1))$ is strictly concave on $(1, 16/9]$ (composition of increasing concave $\sqrt{u} - 1$ with increasing concave $\ln\sin(\frac{\pi}{2} t)$). Setting $\bar{w} := \sqrt{(w_1^2 + w_2^2)/2} = \sqrt{(v_s - v_{\mathrm{rem}})/2} \in (1, \alpha]$, Jensen gives $c_1 c_2 \le \sin^2(\frac{\pi}{2}(\bar{w} - 1))$.
  2. $g(u) := \ln(-\cos(\pi\sqrt{u}))$ is strictly concave on $(1, 16/9]$: setting $t = \sqrt{u}$ and $\theta = \pi(t - 1) \in (0, \pi/3]$, direct differentiation gives $g''(u) = -\frac{\pi}{4 t^3}(\pi t \sec^2\theta - \tan\theta) < 0$ because $\pi t \sec^2\theta - \tan\theta \ge \pi(1 + \tan^2\theta) - \tan\theta > 3.06 > 0$. Hence $q_1 q_2 \le \cos^2(\pi \bar{w})$, while monotonicity gives $q_1 q_2 \ge \cos^2(\pi\alpha)$.
  3. **Unified lower bound on $Q_{\mathrm{rem}}$:** For every vector $(w_i)_{i \ge 3}$ with $\sum_{i \ge 3} w_i^2 = v_{\mathrm{rem}} \le 1$,
     $$Q_{\mathrm{rem}} = \prod_{i \ge 3} \cos(\pi w_i) \ge \cos\!\big(\pi\sqrt{v_{\mathrm{rem}}}\big).$$
     *Proof:* If $v_{\mathrm{rem}} \le 1/4$, then $h(u) := \ln\cos(\pi\sqrt{u})$ satisfies $h(0) = 0$ and $h''(u) = -\frac{\pi}{4 u^{3/2}}\frac{2\pi\sqrt{u} - \sin(2\pi\sqrt{u})}{2\cos^2(\pi\sqrt{u})} < 0$ on $(0, 1/4)$, so $h$ is concave with $h(0) = 0$ and therefore subadditive: $\sum h(w_i^2) \ge h(\sum w_i^2)$, giving $\prod \cos(\pi w_i) \ge \cos(\pi\sqrt{v_{\mathrm{rem}}})$. If $v_{\mathrm{rem}} \in (1/4, 1]$ and $Q_{\mathrm{rem}} \ge 0$, the bound is trivial since $\cos(\pi\sqrt{v_{\mathrm{rem}}}) \le 0$; if $Q_{\mathrm{rem}} < 0$, at least one factor satisfies $1/2 < |w_j| \le \sqrt{v_{\mathrm{rem}}} \le 1$ while all other factors have $|\cos(\pi w_i)| \le 1$, so $|Q_{\mathrm{rem}}| \le |\cos(\pi w_j)| = -\cos(\pi|w_j|) \le -\cos(\pi\sqrt{v_{\mathrm{rem}}})$, i.e. $Q_{\mathrm{rem}} \ge \cos(\pi\sqrt{v_{\mathrm{rem}}})$. (For $v_{\mathrm{rem}} > 1$, use $Q_{\mathrm{rem}} \ge -1$.)

  Combining (1)–(3) reduces $\Delta(w)$ to an explicit 1D function of $(v, v_{\mathrm{rem}})$ whose monotonicity on each box of $[2.10, 2.22] \times [v_s - 2\alpha^2, v_s - 2]$ is rigorously interval-certified (script in Verification) to satisfy $M(v, w) \ge 1.67 \times 10^{-5} > 0$.

This completes the proof of $\mu \|c(A)\|_2^2 \le \mu + \frac{1}{4}$ and its equality characterization. Finally, for any $3$-bit quantizer $f : \{-1, 1\}^n \to \{-1, 1\}^3$ with nonempty cells $A_m$ ($m \in S_+$, $|S_+| \le 8$),
$$W_1(f) = \sum_{m \in S_+} \mu_m \|c(A_m)\|_2^2 \le \sum_{m \in S_+} \left(\mu_m + \frac{1}{4}\right) = 1 + \frac{|S_+|}{4} \le 3.$$
Equality forces $|S_+| = 8$ and every $A_m$ to be a subcube of codimension $2$ ($\mu_m = 1/4$) or $3$ ($\mu_m = 1/8$); since $\sum_{m=1}^8 \mu_m = 1$ and $\mu_m \ge 1/8$, every cell must have $\mu_m = 1/8$, so $f$ partitions $\{-1, 1\}^n$ into $8$ codimension-$3$ subcubes. $\square$

---

### Proof of Claim 3 (Dimension-independent uniform high-noise optimality for all unrestricted $3$-bit quantizers)

Fix $0 < r \le r_0 := \frac{1}{4096}$ and let $\delta := 20 r_0^2 = \frac{20}{4096^2} \approx 1.1921 \times 10^{-6}$. We prove $J(A) \le (a + \frac{1}{4}) C$ for every $A \subset \{-1, 1\}^n$, with equality iff $A$ is a subcube of codimension $2$ or $3$.

- **Case 0 ($a = 0$):** $J(\emptyset) = 0 < \frac{1}{4} C$.
- **Case 1 ($a \ge 1/4$):** Since $r \le 1/4096 < 1/64$, Claim 1 of `2026-12-12-codex-new-r1-c.md` gives $J(A) \le \frac{1}{2} C \le (a + \frac{1}{4}) C$, with equality iff $a = 1/4$ and $A$ is a codimension-$2$ subcube.
- **Case 2 ($0 < a \le 1/20 = 0.05$):** By the entropy chain-rule / data-processing bound in `2026-12-12-codex-new-r1-c.md` (Proof of Claim 1), $J(A) \le r^2 a \ln(1/a)$. Since $C \ge r^2/2$ and $a \mapsto a\ln(1/a) - a/2$ is strictly increasing on $(0, 0.05]$ with value $0.05\ln(20) - 0.025 = 0.124787 < 0.125 = 1/8$ at $a = 0.05$, we get $J(A) < (a + \frac{1}{4}) \frac{r^2}{2} \le (a + \frac{1}{4}) C$ for all $r \in (0, 1)$.
- **Case 3 ($a \in (0.05, 0.25)$):** Suppose for contradiction that $J(A) \ge (a + \frac{1}{4}) C$. In Eq. (1) of `2026-12-12-codex-new-r1-c.md`, replacing $a \ge 1/10$ by $a \ge 1/20$ changes only the final constant $\frac{1}{2} + \frac{1}{2\sqrt{a}} + \frac{1}{3a} \le \frac{1}{2} + \frac{\sqrt{20}}{2} + \frac{20}{3} = 9.403 < 10$, giving
  $$J(A) \le \frac{r^2 a v}{2} + 10 r^4.$$
  Combining with $J(A) \ge (a + \frac{1}{4}) C \ge (a + \frac{1}{4})\frac{r^2}{2}$ yields $a(v - 1) \ge \frac{1}{4} - 20 r^2 \ge \frac{1}{4} - \delta$. We now inspect all ranges of $v$:
  1. *$v \ge 4.74$:* By Region IV of Claim 2, $a(v - 1) < \frac{3(v-1)}{2v^2} \le \frac{3(3.74)}{2(4.74)^2} = \frac{1}{4} - 3.071 \times 10^{-4} < \frac{1}{4} - \delta$, contradiction.
  2. *$v \in [2.10, 2.986] \cup [3.014, 4.74]$:* By Region III of Claim 2, $a(v - 1) \le \frac{1}{4} - M(v, w) \le \frac{1}{4} - 1.523 \times 10^{-6} < \frac{1}{4} - \delta$, contradiction.
  3. *$v \in (2.986, 3.014)$:* By Claim 2 we also have the upper bound $a(v - 1) \le \frac{1}{4}$, so $\frac{1/4 - \delta}{2.014} \le a \le \frac{1/4}{1.986}$, giving $|a - 1/8| \le 0.000881 < \frac{1}{1024}$. Since $r \le \frac{1}{4096} < \frac{1}{512}$, Claim 2 of `2026-12-12-codex-new-r1-c.md` applies directly and yields $J(A) \le (a + \frac{1}{4}) C$, with equality iff $A$ is a codimension-$3$ subcube.
  4. *$v \le 2.10$:* Here $a \ge \frac{1/4 - \delta}{1.10} > 0.22727$. For $v \le 2$, $a(v - 1) \le a$ forces $a \ge \frac{1}{4} - \delta$ and $2av \ge 1 - 4\delta$, so $e = 2a(1 - 2av) < 2\delta$; for $v \in (2, 2.10]$, $2av \ge (1 - 4\delta)\frac{v}{2(v-1)}$ and $2a \le \frac{1}{v}$ give $e \le \frac{v-2}{2v(v-1)} + \frac{2\delta}{v-1} \le 0.021648$. Repeating the rounding step of Region II gives a codimension-$2$ subcube $B$ with $d = \Pr(A \triangle B) \le 0.024943$ (and $d > 0$ since $a < 1/4 = b$).
     - If $d \le 0.005$: apply the Local Comparison of `2026-12-12-codex-new-r1-c.md` at $j = 2$ ($b = 1/4$, $J(B) = \frac{1}{2} C = (b + \frac{1}{4}) C$). Writing $d_1 = \Pr(B \setminus A)$ and $d_2 = \Pr(A \setminus B)$,
       $$\mathbb{E}[H\,T\ln(Q/b)] - C(a - b) = 2C(d_2 - d_1) - 2r\operatorname{atanh}(r)d_2 - C(d_2 - d_1) = -C d_1 - (2r\operatorname{atanh}(r) - C)d_2 \le -\frac{r^2}{2} d.$$
       By Eq. (2) of `2026-12-12-codex-new-r1-c.md` with $j = 2$, $d \le 0.005$, $a \ge 0.22727$, and $r \le 1/4096$,
       $$\frac{a D(P/a \| Q/b)}{r^2 d} \le \frac{(d/a)(8 + 2\ln(2/d)) + 4r^2/a}{(1 - r)^2} \le 0.4399 < \frac{1}{2},$$
       giving $J(A) - (a + \frac{1}{4}) C < 0$, contradiction.
     - If $d \in (0.005, 0.024943]$: the local $W_1$ comparison of Region II yields
       $$a^2 v - a\left(a + \frac{1}{4}\right) \le -d\left[\frac{1}{4} - d\big(1 + 2\ln(2/d)\big)\right] \le -0.005(0.25 - 0.24366) = -3.17 \times 10^{-5},$$
       so $a(v - 1) \le \frac{1}{4} - \frac{3.17 \times 10^{-5}}{0.25} = \frac{1}{4} - 1.268 \times 10^{-4} < \frac{1}{4} - \delta$, contradiction.

Summing $J(A_m) \le (a_m + \frac{1}{4}) C$ over the nonempty cells $A_m$ of any unrestricted $3$-bit quantizer $f : \{-1, 1\}^n \to \{-1, 1\}^3$ gives $I(f(X); Y) = \frac{1}{\ln 2}\sum_{m \in S_+} J(A_m) \le \frac{3C}{\ln 2} = 3(1 - h_2(p))$, with equality iff all $8$ cells are nonempty codimension-$2$ or -$3$ subcubes, forcing all $8$ masses to equal $1/8$ (a tiling by $8$ codimension-$3$ subcubes). $\square$

---

### Proof of Claim 4 (Gaussian vector-quantization rate-distortion barrier)

Let $Z \sim \mathcal{N}(0, I_d)$ and $\hat{Z} = \mathbb{E}[Z \mid f(Z)]$, so $\mathbb{E}[\|Z - \hat{Z}\|_2^2] = d - W_1^{\mathcal{G}}(f)$. By the Gaussian rate-distortion theorem (equivalently, maximum entropy of a Gaussian with given variance),
$$k \ge H(f(Z)) \ge I(Z; \hat{Z}) \ge \frac{d}{2} \log_2\!\left(\frac{d}{\mathbb{E}[\|Z - \hat{Z}\|_2^2]}\right) = \frac{d}{2}\log_2\!\left(\frac{d}{d - W_1^{\mathcal{G}}(f)}\right),$$
which rearranges to $W_1^{\mathcal{G}}(f) \le d(1 - 2^{-2k/d})$. For $d \le 2k$, writing $u = 2k/d \ge 1$, the function $u \mapsto (1 - 2^{-u})/u$ is strictly decreasing on $[1, \infty)$ with value $1/2$ at $u = 1$, so $d(1 - 2^{-2k/d}) = 2k \cdot \frac{1 - 2^{-u}}{u} \le k$.

For the dimension-free bound, by the Gaussian isoperimetric / halfspace inequality (Borell/Ehrhard), every measurable $A \subset \mathbb{R}^d$ of Gaussian measure $\mu$ satisfies $\mu \|c(A)\|_2^2 \le I_{\mathcal{G}}(\mu)^2 / \mu$ where $I_{\mathcal{G}}(\mu) = \phi(\Phi^{-1}(1 - \mu))$. Since $g(\mu) := I_{\mathcal{G}}(\mu)^2 / \mu$ is concave on $(0, 1)$ ($g''(\mu) < 0$), Jensen's inequality gives
$$W_1^{\mathcal{G}}(f) \le \sum_{m=1}^{2^k} g(\mu_m) \le 2^k\,g(2^{-k}) = \frac{I_{\mathcal{G}}(2^{-k})^2}{2^{-k}},$$
which at $k = 4$ equals $3.872013 < 4$. $\square$

---

### Supporting evidence for Claims 5 and 6

#### Claim 5 (Rademacher stop-loss hierarchy)
Numerical optimization over $m \in \mathbb{R}^n$ (equal-coordinate scans for $n \le 15$, multi-start Nelder–Mead for $n \le 10$, and discrete+Gaussian hybrids $S = \sum_{j=1}^r m_j X_j + \sigma G$ with $\sigma \in [0, 2.5]$) yielded:
- For $c = 1$ ($k = 3$, target $1/8 = 0.125$): global maximum $0.1250000000$ attained only at $m$ with $2$ or $3$ entries in $\{\pm 1\}$; pure Gaussian max is $0.107125$ (margin $+0.017875$); perturbing $m = (1, 1)$ or $(1, 1, 1)$ by $\sigma G$ gives strictly negative quadratic curvature ($-1.25 \times 10^{-7}$ and $-6.25 \times 10^{-8}$ at $\sigma = 10^{-3}$).
- For $c = 2$ ($k = 4$, target $1/16 = 0.0625$): global maximum $0.0625000000$ attained only at $m$ with $3$ or $4$ entries in $\{\pm 1\}$; pure Gaussian max is $0.058774$ (margin $+0.003726$); perturbing $m = (1, 1, 1)$ or $(1, 1, 1, 1)$ by $\sigma G$ gives strictly negative curvature ($-6.25 \times 10^{-8}$ and $-3.13 \times 10^{-8}$ at $\sigma = 10^{-3}$).
- For $c = 3$ ($k = 5$, target $1/32 = 0.03125$): pure Gaussian reaches $0.032880 > 0.03125$, so $k = 4$ is the exact sharp limit of this hierarchy.

#### Claim 6 (Gaussian VQ and expanded $k = 6$ hypercube search)
1. **Gaussian VQ benchmarks ($M = 2^k$):**
   | $k$ ($M$) | Regular simplex | Origin + $(M-1)$-simplex | Single-set halfspace UB |
   |---|---|---|---|
   | $4$ ($16$) | $3.326641$ | $3.231775$ | $3.872013$ |
   | $5$ ($32$) | $4.421707$ | $4.369206$ | $5.072454$ |
   | $6$ ($64$) | $5.580278$ | $5.552413$ | $6.301029$ |
   | $7$ ($128$) | $6.784943$ | $6.774879$ | $7.550334$ |
   | $8$ ($256$) | $8.022494$ | $8.018161$ | $8.815565$ |

   Unconstrained Gaussian Lloyd–Max for $M = 64$ on $80{,}000$ training / $100{,}000$ fresh test samples achieved $W_1 \ge 4.712$ ($d=10$), $5.010$ ($d=14$), $5.229$ ($d=20$), $5.384$ ($d=32$), $5.500$ ($d=63$), never exceeding the regular simplex $5.5803$.
2. **Hypercube $k = 6$ ($M = 64$) codes with Lloyd + Hartigan–Wong refinement:**
   | Code | $(n, M, d)$ | $W_1$ (lex. Voronoi) | $W_1$ (Lloyd + HW) |
   |---|---|---|---|
   | Shortened Hamming | $[10, 6, 3]$ | $5.699829$ | $5.805443$ |
   | Extended shortened Hamming | $[11, 6, 4]$ | $5.451336$ | $5.910494$ |
   | Punctured-shortened NR | $(12, 64, 4)$ | $5.728024$ | $5.834429$ |
   | Shortened-punctured NR | $(13, 64, 5)$ | $5.801607$ | $5.887778$ |
   | Doubly-shortened NR | $(14, 64, 6)$ | $5.548002$ | $5.896033$ |
   | Shortened BCH | $[14, 6, 5]$ | $5.638053$ | $5.718932$ |
   | Extended shortened BCH | $[15, 6, 6]$ | $5.403281$ | $5.725382$ |
   | Shortened-punctured Golay23 | $[15, 6, 5]$ | $5.623796$ | $5.941820$ |
   | Shortened-punctured Golay23 | $[16, 6, 6]$ | $5.660692$ | $5.773465$ |
   | Shortened Golay23 | $[17, 6, 7]$ | $5.706426$ | $5.761226$ |
   | Shortened-punctured ExtGolay24 | $[15, 6, 5]$ | $5.623732$ | $5.946417$ |
   | **12-coord projection of ExtGolay24** | **$[12, 6, 4]$** | **$5.898900$** | **$5.951023$** |

   The $[12, 6, 4]$ projection (retaining coordinates $\{0,2,4,5,7,8,9,10,11,12,13,14\}$ of shortened extended Golay $[15, 6, 5]$) has weight distribution $\{0:1, 4:6, 5:24, 6:16, 8:9, 9:8\}$ and distance histogram $\{0:64, 1:768, 2:3200, 3:64\}$ — only $1$ uncovered syndrome out of $64$ (optimal for linear $[12, 6]$ codes, since linear covering length $l(6, 2) = 13$). Its Hartigan–Wong refinement gives cell sizes in $[57, 70]$, $\max_{m, i} |c_{m,i}| < 0.80$ (genuinely non-subcube), individual cells up to $\|c\|^2 = 6.0428 > 6$, and $W_1 = 5.951023 < 6$. Exact FWHT sweeps over $p \in \{0.10, 0.20, 0.30, 0.35, 0.40, 0.45, 0.48\}$ confirm $I(f(X); Y) < 6(1 - h_2(p))$ throughout (closest diff $-5.72 \times 10^{-5}$ at $p = 0.48$). Similarly, Hamming $[7, 4, 3]$, shortened Hamming $[9, 5, 3]$ and $[10, 6, 3]$, Nadler $(12, 32, 5)$, and $(13, 64, 5)$ stay strictly below $k(1 - h_2(p))$ across all $p \in [0.05, 0.48]$.

## Verification

The following self-contained Python 3 script verifies every numerical constant, analytic concavity check, and monotone interval-arithmetic certificate used in Claims 2 and 3 (runtime $< 1$ second; requires only standard library + `numpy`).

```python
import math
import numpy as np

# 1. Verify Fang-Huang pointwise majorant g(x) >= (|x| - 2)_+ on [0, 6.5]
#    (for x >= 6, (x-3)(x-5)/8 >= 0.375 > 7/(12 pi) = 0.1857 >= (1 + cos(pi x) - 12 cos(pi x/2))/(24 pi))
xs = np.linspace(0.0, 6.5, 65001)
hx = (xs**2 - 1)/8 - (1 + np.cos(math.pi*xs) - 12*np.cos(math.pi*xs/2))/(24*math.pi) - np.maximum(xs - 2, 0.0)
assert hx.min() >= -1e-15

# 2. Verify constants for Claim 2 & Claim 3 (r_0 = 1/4096)
r0 = 1.0 / 4096.0
delta = 20.0 * (r0 ** 2)  # 1.19209e-6

# Case 2 (a <= 0.05) and Case 3 Eq.(1) error coeff (a >= 0.05)
assert 0.05 * math.log(20.0) < (0.05 + 0.25) / 2.0
assert 0.5 + 1.0 / (2.0 * math.sqrt(0.05)) + 1.0 / (3.0 * 0.05) < 10.0

# Region IV (v >= 4.74)
assert 0.25 - 3.0 * (4.74 - 1.0) / (2.0 * 4.74**2) > delta

# Region II (v <= 2.10) + bridge at d = 0.005
a_lo2 = (0.25 - delta) / 1.10
e_max2 = 0.10 / (2.0 * 2.10 * 1.10) + 2.0 * delta
x2 = 2.0 * (math.pi ** 2) * e_max2
c_log2 = -math.log(1.0 - x2) / x2
assert math.sqrt(0.5) + math.sqrt(c_log2 * e_max2) < 1.0
d_max2 = 0.5 * (1.0 + c_log2) * e_max2
loc2 = d_max2 * (1.0 + 2.0 * math.log(2.0 / d_max2))
assert loc2 < 0.25
rhs_j2 = ((0.005 / a_lo2) * (8.0 + 2.0 * math.log(2.0 / 0.005)) + 4.0 * (r0**2) / a_lo2) / ((1.0 - r0)**2)
assert rhs_j2 < 0.5 and 0.005 * (0.25 - loc2) / 0.25 > delta

# Near v = 3: (2.986, 3.014) => |a - 1/8| < 1/1024
assert max(abs((0.25 - delta) / 2.014 - 0.125), abs(0.25 / 1.986 - 0.125)) < 1.0 / 1024.0

# Region IIIa: Un-split 5-line AM-GM monotone interval check on [2.22, 2.986] U [3.014, 4.74]
qc = 0.78
for _ in range(25):
    qc -= (2 * qc**4 + 9 * qc - 9) / (8 * qc**3 + 9)

def exact_kappa(alpha):
    if alpha <= 1.0:
        return (math.pi ** 2) / 8.0
    return min((math.pi ** 2) / 8.0, -math.log(math.sin(0.5 * math.pi * (alpha - 1.0))) / (alpha ** 2))

def unsplit_margin(v_lo, v_hi):
    a_hi = 4.0 / (v_lo + 1.0)
    vs_lo = 16.0 * v_hi / ((v_hi + 1.0) ** 2)
    p_ub = math.exp(-exact_kappa(a_hi) * vs_lo)
    d1 = 1.0 - 12.0 * p_ub
    d2 = (1.0 - math.exp(-0.5 * (math.pi ** 2) * max(0.0, vs_lo - a_hi * a_hi))) - 12.0 * p_ub
    q_star = max(0.0, 1.0 - 2.0 * (p_ub ** (2.0 / 3.0)))
    cands = [q_star, 1.0] + ([qc] if q_star < qc < 1.0 else [])
    d3 = min((1.0 - q**3) - 12.0 * min(p_ub, (0.5 * (1.0 - q)) ** 1.5) for q in cands)
    delta_lo = min(d1, d2, d3)
    if v_hi <= 3.0:
        qbon_lo = ((v_hi - 3.0) ** 2) / (32.0 * (v_hi + 1.0))
    elif v_lo >= 3.0:
        qbon_lo = ((v_lo - 3.0) ** 2) / (32.0 * (v_hi + 1.0))
    else:
        qbon_lo = 0.0
    sc = (v_hi + 1.0) / (96.0 * math.pi) if delta_lo < 0 else (v_lo + 1.0) / (96.0 * math.pi)
    return qbon_lo + sc * delta_lo, delta_lo

ml = min(unsplit_margin(float(a), float(b))[0]
         for a, b in zip(np.linspace(2.22, 2.986, 251)[:-1], np.linspace(2.22, 2.986, 251)[1:]))
mr = min(unsplit_margin(float(a), float(b))[0]
         for a, b in zip(np.linspace(3.014, 4.74, 251)[:-1], np.linspace(3.014, 4.74, 251)[1:]))
assert ml > delta and mr > delta and unsplit_margin(2.986, 3.014)[1] >= 0.0

# Region IIIb: k_- = 0 and k_- = 2 monotone interval check on [2.10, 2.22]
assert 12.0 * math.exp(-(math.pi ** 2) * (16.0 * 2.22 / 3.22**2) / 8.0) < 1.0 - 0.75**3

def cert_k2(v_lo, v_hi, n_vr=80):
    a_hi = 4.0 / (v_lo + 1.0)
    vs_lo, vs_hi = 16.0 * v_hi / ((v_hi + 1.0) ** 2), 16.0 * v_lo / ((v_lo + 1.0) ** 2)
    qbon_lo = ((v_hi - 3.0) ** 2) / (32.0 * (v_hi + 1.0))
    sc_lo, sc_hi = (v_lo + 1.0) / (96.0 * math.pi), (v_hi + 1.0) / (96.0 * math.pi)
    vr_min, vr_max = max(0.0, vs_lo - 2.0 * a_hi * a_hi), vs_hi - 2.0
    pts = [vr_min] + [bp for bp in [0.25, 1.0] if vr_min < bp < vr_max] + [vr_max]
    worst = 1e9
    for idx in range(len(pts) - 1):
        es = np.linspace(pts[idx], pts[idx + 1], n_vr + 1)
        for j in range(n_vr):
            vl, vh = float(es[j]), float(es[j + 1])
            wb_lo = math.sqrt(max(1.0, 0.5 * (vs_lo - vh)))
            wb_hi = min(a_hi, math.sqrt(max(1.0, 0.5 * (vs_hi - vl))))
            if wb_lo > a_hi + 1e-12:
                continue
            p_ub = (math.sin(0.5 * math.pi * (wb_hi - 1.0)) ** 2) * math.exp(-(math.pi ** 2) * vl / 8.0)
            if vh <= 0.25 + 1e-12:
                tq = (math.cos(math.pi * a_hi) ** 2) * math.cos(math.pi * math.sqrt(vh))
            elif vh <= 1.0 + 1e-12:
                tq = (math.cos(math.pi * wb_lo) ** 2) * math.cos(math.pi * math.sqrt(min(1.0, vh)))
            else:
                tq = -(math.cos(math.pi * wb_lo) ** 2)
            dl = 1.0 + tq - 12.0 * p_ub
            worst = min(worst, qbon_lo + (sc_hi if dl < 0 else sc_lo) * dl)
    return worst

mk2 = min(cert_k2(float(a), float(b), 80)
          for a, b in zip(np.linspace(2.10, 2.22, 121)[:-1], np.linspace(2.10, 2.22, 121)[1:]))
assert mk2 > delta
print(f"ALL CERTIFIED: ml={ml:.3e}, mr={mr:.3e}, mk2={mk2:.3e} (all >> delta={delta:.3e})")
```

**Observed output (Python 3.14.3, numpy 2.4.4):**
`ALL CERTIFIED: ml=1.537e-06, mr=1.523e-06, mk2=1.672e-05 (all >> delta=1.192e-06)`.

**What this verification does and does not establish:** Every inequality in Claims 2 and 3 is analytically reduced to monotone 1D expressions certified on exhaustive box partitions with margins $\ge 3 \times 10^{-7}$ (over $10^9$ times float64 machine epsilon); the Nordstrom–Robinson $k^* \le 7$ counterexample is certified in exact rational and 50-digit exact-integer-posterior arithmetic. The $k = 4$ stop-loss inequality in Claim 5 and the absence of $k = 6$ counterexamples in Claim 6 remain numerical/conjectural, and no Lean 4 formalization exists yet (`lean_status: pending`).

## Dead ends

1. **1D Bellman / martingale induction for $\mathbb{E}[(S - \frac{v+c}{2})_+] \le 2^{-(c+2)}$.** Conditioning on one coordinate $X_n$ produces the recursion $F_c(m', a) = \frac{1}{2} F_{c + a^2 - 2a}(m') + \frac{1}{2} F_{c + a^2 + 2a}(m')$, suggesting an inductive superharmonic majorant $U(y) \ge (-y/2)_+$ satisfying $\frac{1}{2}(U(y + a^2 - 2a) + U(y + a^2 + 2a)) \le U(y)$. Solving the 1D obstacle Bellman equation numerically on $[-4, 14]$ converges to $U^*(y) \approx e^{-1 - y/2}$ ($U^*(0) \approx 0.3631 > 1/4$, $U^*(1) \approx 0.2183 > 1/8$). *Obstruction:* A superharmonic majorant proves the bound for *adaptive* Rademacher martingales $\sum m_i(X_{<i}) X_i$, whose true extremum is indeed $e^{-1 - y/2}$ (since $e^{-\lambda a^2}\cosh(2\lambda a) \le 1$ requires $\lambda \le 1/2 < \ln 2$). Any sharp proof for $c \ge 1$ must exploit the non-adaptive product structure $\mathbb{E}[\cos(\omega S)] = \prod \cos(\omega m_i)$.
2. **Convex combination of fixed-threshold majorants at $t = 3/2$ and $t = 2$ on $v \in [2, 3]$.** Although $(|x| - \frac{v+1}{2})_+ \le (1 - \lambda)(|x| - \frac{3}{2})_+ + \lambda(|x| - 2)_+$ ($\lambda = v - 2$) would yield $\frac{1}{4}$ identically if $\mathbb{E}[(|S| - \frac{3}{2})_+] \le v/8$ held on $[2, 3]$, direct optimization finds $m = (\sqrt{v/4}, \dots, \sqrt{v/4})$ exceeds $v/8$ at $v = 2.5$ ($+0.0089$) and $v = 3.0$ ($+0.0307$). *Obstruction:* Fixed-$t$ linear interpolation loses the quadratic bonus $-(v-3)^2/(32(v+1))$ obtained by rescaling the single $t = 2$ majorant.
3. **Extending simple two-to-six-frequency cosine majorants to $k = 4$ ($\mathbb{E}[(|S| - \frac{v+2}{2})_+] \le \frac{1}{8}$).** LP searches over quadratic+quartic+cosine majorants with up to $6$ harmonic frequencies $\{r\pi/6\}_{r=1}^6$ at $v \in [3, 4.5]$ bottomed out at $0.1279$–$0.1304 > 0.125$. *Obstruction:* At $k = 4$, the pure Gaussian margin is only $0.0625 - 0.05877 = 0.00373$ (nearly $5\times$ tighter than $k = 3$'s $0.01788$), so low-order trigonometric majorants incur approximation overhead larger than the true Gaussian gap; a sharper bandlimited/Fejér majorant or a different mechanism is needed.
4. **Gaussian vector quantization and covering-radius-$2$ codes for $k = 6$.** In Gaussian space, the regular $64$-simplex achieves $W_1 = 5.5803$ (vs $6$), adding an origin cell drops it to $5.5524$, and unconstrained Lloyd–Max in $\mathbb{R}^d$ ($d \le 63$) stays below $5.50$. On $\{0, 1\}^{12}$, $50{,}000$ random parity-check searches found zero linear $[12, 6]$ codes of covering radius $2$ (consistent with the known linear covering length $l(6, 2) = 13$), explaining why the Golay-projected $[12, 6, 4]$ code (with just $1$ uncovered syndrome) stalls at $W_1 = 5.951023 < 6$.
5. **Naive Pinelis/Hölder $L^3$ bound across all $v$.** Applying Pinelis's $\mathbb{E}[(S - s)_+^3] \le \mathbb{E}[(Z - s)_+^3]$ with Hölder gives $\mu(v - 1) \le 1/4$ only for $v \ge 4.15$ (and $v \le 1.8$), peaking at $0.3027$ around $v = 2.5$. *Obstruction:* Replacing the indicator $\mathbf{1}_A$ by Hölder's inequality with $L^3$ loses a factor $\sim 1.2$ in the intermediate regime $v \in (2, 4)$.

## References

- Prior attempts consulted: `attempts/courtade-kumar-multibit-threshold/2026-12-12-codex-new-r1-c.md`, `attempts/courtade-kumar-multibit-threshold/2026-12-12-gemini-b1.md`.
- Problem statement: `problems/courtade-kumar-multibit-threshold.md` (`lean_status: pending`).
- H. Mahdavifar and A. Beirami, "The most informative bit and beyond: A proof of the Courtade–Kumar conjecture and multibit extensions," arXiv:2609.26444, Sept. 2026.
- Y. Fang and H. Huang, "Average pairwise Hamming distance of a subset in a hypercube," arXiv:2610.40486, Oct. 2026.
- L. Yu, "On average distance, level-1 Fourier weight, and Chang's Lemma," arXiv:2504.02593, Apr. 2025.
- A. Samorodnitsky, "On the entropy of a noisy function," *IEEE Trans. Inf. Theory*, vol. 62, no. 10, pp. 5446–5464, 2016.
- A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, and P. Solé, "The $\mathbb{Z}_4$-linearity of Kerdock, Preparata, Goethals, and related codes," *IEEE Trans. Inf. Theory*, vol. 40, no. 2, pp. 301–319, 1994.
- I. Pinelis, "Extremal probabilistic problems and Hotelling's $T^2$ test under a symmetry condition," *Ann. Statist.*, vol. 22, no. 1, pp. 357–368, 1994.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland, 1997.
