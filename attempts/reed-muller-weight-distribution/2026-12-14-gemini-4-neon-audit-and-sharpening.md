---
problem: reed-muller-weight-distribution
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This is an independent, fresh-context adversarial audit, sharpening, and publication triage of `2026-12-13-codex-scheduled.md` (and prior attempts `2026-12-12-codex-new-r1-h.md` and `2026-12-12-claude-opus-5-5-referee-weight-exponent.md`). **Audit verdict: CONFIRMED WITH MINOR CITATION/EXPOSITION REPAIRS.** All four main mathematical claims of `2026-12-13-codex-scheduled.md` survive line-by-line verification, with one citation-verification gap (`[K, Eq. (10)]` for $P_b \le N^{-\delta}$, repaired here by a self-contained Talagrand + EXIT Area Theorem derivation) and several compressed technical details made explicit. Pushing strictly further, we prove four new sharpenings: (i) extending the constant-rate shrinking-weight upper bound $b(R)w$ to all doubly transitive linear code sequences across the much wider range $\log_2(N/w) = o(m)$ and unifying the exact asymptotic across $1 \le w \le aN$ with $\log_2(N/w) = o(\sqrt{m})$; (ii) completing the fixed-degree cumulative leading constant down to minimum distance ($2^{-d} \le x < 2^{1-d}$), where $\log_2 A_{\le \lfloor xN \rfloor}(d, m) = (d - 2 + 2e)m + O_{d,e}(1)$ without regularity, plus plateau-compactness uniformity; (iii) generalizing the exact-weight bias-doubling formula $\log_2 A_{xN}(d, m) = t_d(x)\binom{m}{d-1} + O_{d,x}(m^{d-2})$ from cubics ($d = 3$) to **every** degree $d \ge 3$, together with an exact if-and-only-if characterization of when exact cubic weight matches cumulative cubic weight at leading order; and (iv) constructing for **every** degree $d \ge 3$ an explicit attainable weight $x_d \in (1/4, 1/2)$ (starting at the 9-bit cubic $x_3 = 37/128$, smaller than the 12-bit $175/512$ example) where the cumulative log count is $\binom{m}{d-1} + O_d(m^{d-2})$ while the exact-weight log count drops by at least a full power of $m$ to $O_d(m^{d-2})$, as well as multi-step plateau drops $e = r+1$ vs $t_d = r$ for every $r \ge 0$. **Publication triage: Hold / Do Not Paper right now** (blocked by the repository Lean 4 verification gate and direct PDF verification of cited theorem/equation numbers; mathematically, the fixed-degree framework + all-degree sharpenings reach **Full-Paper Preprint** depth once formalized).

## Approach

1. **Line-by-line adversarial audit:** Re-derived every inequality, domain condition, carry identity, nonclassical degree-preservation step, finiteness bootstrap, and divisibility gadget in `2026-12-13-codex-scheduled.md` (and the underlying exact-weight construction in `2026-12-12-codex-new-r1-h.md`). Checked primary literature via web searches for Kudekar et al. (2016/2017), Talagrand (1994), Bhowmick–Lovett (2015), Bhattacharyya et al. (2013), Kaufman–Lovett–Porat (2012), Kasami–Tokura (1970), Kasami–Tokura–Azumi (1976), Abawonse–Hązła–O'Donnell (2025), and Khodabandeh–Shinkar (2026).
2. **Independent verification code:** Re-ran `code/referee_checks.py` and `code/weighted_templates.py`, then wrote an independent standard-library script `code/verify_rm_weight_audit.py` testing binomial CLT scaling, bit-1 gadget disjointness/weight/degree, disjoint-variable nonclassical lifts and 44,790 exact `Fraction` carry identities, larger weighted-template spaces (including $n_z = 3$), nontrivial-stabilizer substitutions ($K \ne \{0\}$), exhaustive $\mathrm{RM}(3,4)$ and $\mathrm{RM}(2,5)$ spectra, and exact rational/modular checks of our all-degree phase-drop theorem for $d = 3, \dots, 100$.
3. **Sharpenings:** Exploited (a) Talagrand's variance inequality for $p$-biased monotone transitive functions in Part I; (b) Kasami–Tokura's classification of weights $< 2d_{\min}$ and Sloane–Berlekamp's quadratic enumerator to close $[2^{-d}, 2^{1-d})$ and classify $B_d \cap (1 - 2^{2-d}, 1]$; and (c) the simple observation that $2(d-1) > d$ for **all** $d \ge 3$, which forces cost-$(d-1)$ templates to be affine-linear in $z$ with affine $P_i(y)$ at every degree $d \ge 3$, not only $d = 3$.

## Claims

All logarithms are binary ($\log = \log_2$). Write $N = 2^m$, $A_w = A_w(r, m)$, $a(R) = 1 - 2^{R-1}$, $b(R) = -\log_2(2^{1-R} - 1)$, and let $B_d$ be the set of signed biases $\mathbb{E}[(-1)^G]$ of Boolean polynomials $G$ of degree at most $d$ on any finite number of uniform bits.

1. **[proved]** *(Audit verdict on `2026-12-13-codex-scheduled.md` Claims 1–4.)* All four claims of `2026-12-13-codex-scheduled.md` hold as stated, conditioned on the cited published inputs (Talagrand's sharp-threshold inequality / Kudekar et al. on BEC, the $q=2$ noisy-function inequality of Samorodnitsky / Hązła–Samorodnitsky–Sberlo / Abbe–Sberlo–Shpilka–Ye / Abawonse–Hązła–O'Donnell, and the nonclassical polynomial regularity and degree-preservation theorems of Bhattacharyya et al. / Bhowmick–Lovett). The single citation-precision repair is replacing the unverified equation citation `[K, Eq. (10)]` with a self-contained derivation of $P_b(\lambda) \le N^{-\delta}$ from Talagrand's inequality and the EXIT Area Theorem.

2. **[proved]** *(Sharpening of Claim 1: wider upper-bound range and unified linear regime.)*
   - **(a) Doubly transitive upper bound up to $\log_2(N/w) = o(m)$:** Let $\{C_m\}$ be **any** sequence of binary linear codes of block lengths $N_m \to \infty$ with doubly transitive permutation groups and rates $R_m \to R \in (0, 1)$. For every sequence of positive integers $w_m \le N_m$ satisfying $\log_2(N_m / w_m) = o(\log_2 N_m)$ (equivalently $w_m = N_m^{1 - o(1)}$),
     $$\limsup_{m\to\infty} \frac{\log_2 \max_{y \in \mathbb{F}_2^{N_m}} |C_m \cap B(y, w_m)|}{w_m} \le b(R).$$
   - **(b) Unified constant-rate RM linear regime:** For $\mathrm{RM}(r_m, m)$ with $k(r_m, m)/N \to R \in (0, 1)$ and **any** sequence of positive integers $w_m \le a(R) N$ with $\log_2(N / w_m) = o(\sqrt{m})$ (covering both fixed relative weights $w_m/N \to x \in (0, a(R)]$ and shrinking weights $w_m/N \to 0$ simultaneously),
     $$\log_2 A_{\le w_m} = (b(R) + o(1)) w_m, \qquad \log_2 \max_y |C \cap B(y, w_m)| = (b(R) + o(1)) w_m,$$
     and $\log_2 A_{w_m} = (b(R) + o(1)) w_m$ whenever $2^{\lceil m/r_m \rceil - 1} \mid w_m$ eventually.

3. **[proved]** *(Sharpening of Claim 2: completion to $[2^{-d}, 2^{1-d})$ and plateau uniformity.)*
   - **(a) Low-weight regime $2^{-d} \le x < 2^{1-d}$ (no regularity lemma needed):** Fix $d \ge 2$ and real $x \in [2^{-d}, 2^{1-d})$, and set $e = \lfloor \log_2 \frac{1}{1 - 2^{d-1} x} \rfloor \ge 1$. Then
     $$\log_2 A_{\le \lfloor xN \rfloor}(d, m) = (d - 2 + 2e) m + O_{d, e}(1).$$
     At every attainable relative weight $x = 2^{1-d}(1 - 2^{-e})$ in $[2^{-d}, 2^{1-d})$, the same formula holds for the exact count $\log_2 A_{xN}(d, m)$. Together with Claim 2 of `2026-12-13-codex-scheduled.md`, this pins down the exact leading term of $\log_2 A_{\le \lfloor xN \rfloor}(d, m)$ for **every** $x \in [2^{-d}, 1/2]$.
   - **(b) Uniformity on compact subintervals of plateaus:** For $d \ge 3$, $1 \le \ell \le d - 2$, $s = d - \ell$, $e \ge 1$, and any fixed $\delta > 0$ with $2^{-\ell}(1 - 2^{-e}) \le 2^{-\ell}(1 - 2^{-(e+1)}) - \delta$, the error term $O_{d, \ell, e, \delta}(m^{s-1})$ in $\log_2 A_{\le \lfloor xN \rfloor}(d, m) = e \binom{m}{s} + O(m^{s-1})$ holds **uniformly** over all $x \in [2^{-\ell}(1 - 2^{-e}),\, 2^{-\ell}(1 - 2^{-(e+1)}) - \delta]$.

4. **[proved]** *(Generalization of Claim 4 to ALL degrees $d \ge 3$ and exact cubic matching criterion.)*
   - **(a) All-degree exact-weight formula at level $d-1$:** For **every** integer $d \ge 3$ and every attainable relative weight $0 < x < 1/2$ of $\mathrm{RM}(d, \cdot)$, put $\beta = 1 - 2x \in (0, 1)$. Then
     $$\log_2 A_{xN}(d, m) = t_d(x) \binom{m}{d-1} + O_{d, x}(m^{d-2}), \qquad t_d(x) = \max\{i \in \mathbb{Z}_{\ge 0} : 2^i \beta \in B_d\}.$$
   - **(b) Exact if-and-only-if matching criterion for cubics ($d = 3$):** For any attainable cubic relative weight $x \in (1/4, 1/2)$ with $\beta = 1 - 2x$ and cumulative coefficient $e(x) = \lfloor \log_2(1/\beta) \rfloor \ge 1$,
     $$\log_2 A_{xN}(3, m) = \log_2 A_{\le xN}(3, m) + O_x(m) \iff t_3(x) = e(x) \iff 2^{e(x)} \beta \in \{1\} \cup \left\{\tfrac{1}{2} + 2^{-\mu-1} : \mu \in \mathbb{Z}_{\ge 1}\right\}.$$
     More generally, for any $d \ge 3$ and attainable $x \in (1/4, 1/2)$ whose normalized bias satisfies $2^{e(x)} \beta \in (1 - 2^{2-d}, 1]$, $t_d(x) = e(x)$ holds if and only if $2^{e(x)} \beta \in \{1\} \cup \{1 - 2^{2-d} + 2^{2-d-\mu} : \mu \in \mathbb{Z}_{\ge 1}\}$.

5. **[proved]** *(All-degree exact-vs-cumulative phase drop and arbitrary-height plateau drop.)*
   - **(a) Full power-of-$m$ drop at every degree $d \ge 3$:** For every integer $d \ge 3$, set $M = 2^{d-1}$ and let $k_d = \min\{k \in \mathbb{Z}_{\ge 1} : (1 - 1/M)^k < 1/2\}$ (so $3 \le k_d \le M - 1$, e.g., $k_3 = 3, k_4 = 6, k_5 = 11$). Put $\beta_d = (1 - 1/M)^{k_d}$ and $x_d = (1 - \beta_d)/2 \in (1/4, 1/4 + 2^{-d}]$, which is attained by the XOR of $k_d$ disjoint degree-$d$ monomials. Then
     $$\log_2 A_{\le x_d N}(d, m) = \binom{m}{d-1} + O_d(m^{d-2}), \qquad \log_2 A_{x_d N}(d, m) = O_d(m^{d-2}).$$
     In particular, for $d = 3$, this already occurs on **9 bits** at $x_3 = 37/128$ ($\beta_3 = 27/64$, $k_3 = 3$), where $\log_2 A_{(37/128)N}(3, m) = \Theta(m)$ (with linear coefficient $e_* \ge 9$) while $\log_2 A_{\le (37/128)N}(3, m) = \binom{m}{2} + O(m)$.
   - **(b) Strict drop on every plateau height $r \ge 0$:** For every $d \ge 3$ and every integer $r \ge 0$, the relative weight $x_{d, r} = (1 - 2^{-r} \beta_d)/2 \in (1/4, 1/2)$ is attained by $G_{d, k_d} + \sum_{j=1}^r y_j z_j$ and satisfies
     $$\log_2 A_{\le x_{d, r} N}(d, m) = (r + 1) \binom{m}{d-1} + O_{d, r}(m^{d-2}), \qquad \log_2 A_{x_{d, r} N}(d, m) = r \binom{m}{d-1} + O_{d, r}(m^{d-2}).$$

## Details

### 1. Line-by-line audit of `2026-12-13-codex-scheduled.md`

We checked every step of Claims 1–4 in `2026-12-13-codex-scheduled.md` and found no mathematical error. Below is our audit log of the delicate points and the one citation repair:

- **Claim 1 (BEC decay rate & citation repair):** Line 60 of `2026-12-13-codex-scheduled.md` asserts "$P_b \le N^{-\delta}$ for some $\delta > 0$" citing `[K, Eq. (10)]` (Kudekar et al., arXiv:1601.04689). We could not confirm from public summaries that Eq. (10) of that arXiv version literally prints $P_b \le N^{-\delta}$; however, the bound is genuinely true for **every** doubly transitive sequence of binary linear codes with rates $R_m \to R \in (0, 1)$, and follows directly from Talagrand's variance inequality [Tal94, Thm. 1.5] plus the EXIT Area Theorem (see Claim 2a below). The rest of Claim 1's proof checks out completely:
  - *Entropy bound:* Under uniform codeword $X \in C$ over $\mathrm{BEC}(\lambda)$, conditioned on the erasure set $E$ and unerased symbols $Y_{\bar{E}}$, the posterior is uniform on a coset of $C_E = \{c \in C : \operatorname{supp}(c) \subseteq E\}$. Hence each coordinate posterior $X_i \mid Y = y$ is either deterministic ($H = 0$, recovered) or $\mathrm{Bernoulli}(1/2)$ ($H = 1$, erased by bit-MAP). Thus $H(X \mid Y) \le \sum_{i=1}^N H(X_i \mid Y) = N P_b(\lambda)$. Combined with the $q = 2$ noisy-function inequality ([ASSY23, Thm. 14] / [AHO25, Thm. 4]), $\log_2 Z(2^\lambda - 1) \le H(X \mid Y) \le N P_b(\lambda)$.
  - *CLT cutoff algebra:* For $Y \sim \mathrm{Bin}(m - u, 1/2)$, mean is $(m - u)/2$ and standard deviation is $\sqrt{m - u}/2$. Thus the standardized cutoff is $((r - u) - (m - u)/2) / (\sqrt{m - u}/2) = (2r - m - u) / \sqrt{m - u} \to \Phi^{-1}(R) - c$, so $k(r - u, m - u) / 2^{m - u} \to R_c = \Phi(\Phi^{-1}(R) - c)$. Verified numerically in `code/verify_rm_weight_audit.py` part [1].
  - *Bit-1 gadget for $w \equiv 2 \pmod 4$:* Since $r/m \to 1/2$, eventually $D_m = 2^{\lceil m/r \rceil - 1} \in \{2, 4\}$, with $D_m = 2 \iff 2r \ge m \iff r \ge \lceil m/2 \rceil$ (for integer $r, m$). When $u \ge 2$, partitioning $\{1, \dots, m\} = S_1 \sqcup S_2$ with $|S_1| = \lfloor m/2 \rfloor$, $|S_2| = \lceil m/2 \rceil$, $1 \in S_1$, $2 \in S_2$ gives $P(x) = \prod_{i \in S_1} x_i \oplus \prod_{j \in S_2} x_j$ of degree $\lceil m/2 \rceil \le r$, vanishing on $\{x_1 = \dots = x_u = 0\}$ (disjoint from the all-zero prefix block!), with weight $g = 2^{\lfloor m/2 \rfloor} + 2^{\lceil m/2 \rceil} - 2 \equiv 2 \pmod 4$ for $m \ge 4$. Since $g = O(2^{m/2}) = o(w)$ for $\log_2(N/w) = O(\sqrt{m})$, $w - g$ is positive, divisible by $4$ (hence divisible by $D_{\text{inner}} \in \{2, 4\}$ eventually), and satisfies $(w - g)/2^{m-u} = (w/2^{m-u})(1 - o(1))$, whose limit points stay in $[a_c/2, a_c] \subset (0, a_c]$. Invoking `[A, Claim 2]` along subsequences is valid because $F_{R_c}$ is strictly increasing on $[0, 1/2]$ and $F_{R_c}(q)/q = b(R_c)$ for all $q \in (0, a_c]$.

- **Claims 2–3 (Nonclassical regularity, digit costs, carries, and finiteness):**
  - *Shift absorption & atom error:* In the nonclassical normal form over $\mathbb{F}_2$ ([BL, Lemma 2.3] / [TZ12, Lemma 1.7]), $P_i(x) = \alpha_i + \sum_{h=0}^{k_i} 2^{-(h+1)} S_{ih}(x) \pmod 1$ with $S_{ih}$ a sum of squarefree monomials of degree $1 \le \deg \le D_i - h$ and $\{0, 1\}$-coefficients. Since $D_i - h \ge 1$, $0 \le k_i \le D_i - 1 < D_i \le d$, so the total number of binary digits is $B = \sum_{i=1}^C (k_i + 1) \le dC$. Replacing $P_i$ by $P_i - \alpha_i$ absorbs constant shifts into the outside function $H$ without altering factor atoms, rank, degree, or depth. With per-atom error $< 2^{-dC - 1} \eta(dC)$, $|\operatorname{wt}(f) - \operatorname{wt}(H)| \le 2^B \cdot 2^{-dC - 1} \eta(dC) \le \frac{1}{2} \eta(dC) < \eta(dC)$. Since $\operatorname{wt}(H) \in \{i 2^{-dC}\}$, this forces $\operatorname{wt}(H) = x$ when $\operatorname{wt}(f) = x$ and $\operatorname{wt}(H) \le x$ when $\operatorname{wt}(f) \le \lfloor xN \rfloor / N \le x$.
  - *Disjoint-variable lift & degree preservation:* Replacing $P_i$ by $Q_i = \sum_{j=0}^{k_i} 2^{-(j+1)} \prod_{a=1}^{D_i - j} X_{ija}$ on disjoint variables (requiring at most $C_0 d(d+1)/2 = O_{d,x}(1)$ variables, fitting inside $\mathbb{F}_2^m$ for large $m$) produces a nonclassical polynomial of degree $\le D_i$ and depth $\le k_i$ with zero carries and digits $b_{ij} = \prod_{a=1}^{D_i - j} X_{ija}$. By degree preservation ([BL, Lemma 2.11] / [BF, Thm. 4.1]), $\frac{1}{2} H(B(X)) \pmod 1$ has nonclassical degree $\le d$, which for $\{0, 1/2\}$-valued functions is identical to ordinary Boolean degree $\le d$ because $-1/2 \equiv +1/2 \pmod 1$ in $\mathbb{T}$. Disjointness prevents monomial cancellation, so every monomial of $H$ has cost $\le d$.
  - *Carries and translation-stabilizer projection:* Multiplying $P_i \equiv \sum_{h=0}^{k_i} 2^{-(h+1)} S_{ih} \pmod 1$ by $2^{j+1}$ gives $b_{ij} \equiv \lfloor 2^{j+1} P_i \rfloor \equiv \sum_{h < j} 2^{j-h} S_{ih} + S_{ij} + \lfloor \sum_{h > j} 2^{j-h} S_{ih} \rfloor \equiv S_{ij} + \lfloor \sum_{h > j} 2^{j-h} S_{ih} \rfloor \pmod 2$ because $2^{j+1}$ and $2^{j-h}$ ($h < j$) are even. Thus cost-$s$ digits take the form $z(x) = v(x) \oplus c(x)$, where $v(x) = (S_{ij} \bmod 2)_{D_i - j = s}$ are degree-$\le s$ Boolean polynomials and both $y(x)$ and $c(x)$ are determined by the cheaper terms $\{S_{ih} : D_i - h < s\}$, which take at most $d C_0 \sum_{t=1}^{s-1} \binom{m}{t} = O_{d,x}(m^{s-1})$ bits (including $s = 1$, where no $h > j$ exists and the cost is $O(1)$). Linearity of $M$ (with $\ker M = K$) gives $Mz(x) = Mv(x) \oplus Mc(x)$, so specifying $Mv(x)$ costs $E(H)\binom{m}{s} + O(m^{s-1})$ bits.
  - *Non-circularity of finiteness:* Because $j \in \{1, \dots, d\}$ is finite, the maximal $s$ over **all** finite templates with $E(H) > 0$ exists automatically without bounding $|y| + |z|$. Cost-$> s$ digits must then be unused in every regularized factor (otherwise lowering all other costs to $1$ produces a valid template at cost $> s$ with $E = 1 > 0$). Hence the upper bound holds with $e_{\max}^{\le dC_0}$, and comparing against the substitution lower bound $H^*(y, z + TQ(u))$ as $m \to \infty$ forces $E(H^*) \le e_{\max}^{\le dC_0}$ for every finite template $H^*$ at cost $s$, proving existence of a bounded-size maximizer.
  - *Claim 2 averaging bound:* Every step for $s = d - \ell \ge 2$ is airtight: $2^{-(d-2s)-2} = 2^{-\ell + s - 2} \ge 2^{-\ell} > x$ rules out quadratic $z$-terms, yielding $H = G(y) + z \cdot P(y)$ with $\deg P_i \le \ell$, $E(H) = \dim \operatorname{span}\{P_i\} = h$, and $\Pr[H = 1] \ge \frac{1}{2}\Pr[P \ne 0] = 2^{-h} \sum_{Q \in \operatorname{span}\{P_i\} \setminus \{0\}} \Pr[Q = 1] \ge (1 - 2^{-h}) 2^{-\ell}$.

- **Claim 4 (Cubics):** Completely verified. The affine-to-linear shift argument works because $\beta = 1 - 2x > 0$ forces $\{P = 0\} \ne \emptyset$, and translating to a common zero preserves $E(H) = \dim \operatorname{span}\{P_i\}$ while turning $P_i$ into homogeneous linear forms of rank $E(H)$. The 12-bit $175/512$ obstruction via $2p = 47/128 < 3/8$ and $2p(1-p) = 9823/32768 > 1/4$ is exact.

---

### 2. Proof of Claim 2 (Sharpening of the constant-rate shrinking-weight regime)

**(a) Self-contained proof of $P_b(\lambda) \le N^{-\delta}$ and the $\log_2(N/w) = o(m)$ upper bound.**
Fix $0 < \lambda < 1 - R$ and put $p_1 = \frac{\lambda + (1 - R)}{2} \in (\lambda, 1 - R)$ and $\epsilon = 1 - R - p_1 > 0$. For each $m$, let $h^{(m)}(p) = h_1^{(m)}(p)$ be the bit-MAP EXIT function of coordinate $1$ of $C_m$ on $\mathrm{BEC}(p)$ (identical for all coordinates by transitivity). By double transitivity, the stabilizer of coordinate $1$ acts transitively on the remaining $M = N_m - 1$ coordinates; hence the monotone Boolean function $f_m : \{0, 1\}^M \to \{0, 1\}$ indicating whether bit $1$ cannot be recovered from $Y_{\sim 1}$ is transitive and satisfies $\mu_p(f_m) = h^{(m)}(p)$.

By the EXIT Area Theorem [KKMPSU17], $\int_0^1 h^{(m)}(p)\, dp = R_m \to R$. Since $h^{(m)}$ is nondecreasing, for every $\eta > 0$ we have $R_m \ge (1 - p_1) h^{(m)}(p_1) = (R + \epsilon) h^{(m)}(p_1)$, so choosing $\eta = \frac{\epsilon}{2(R + \epsilon)} > 0$ yields $h^{(m)}(p_1) \le 1 - \eta$ for all sufficiently large $m$.

Now apply Talagrand's variance inequality [Tal94, Thm. 1.5] to the monotone Boolean function $f_m$ under $\mu_p$ for $p \in [\lambda, p_1]$. Writing $I_p = \sum_{j=1}^M I_p^{(j)}(f_m) = \frac{d}{dp} h^{(m)}(p)$ (Russo's formula) and using transitivity ($I_p^{(j)} = I_p / M$ for all $j$), we have $\|\partial_j f_m\|_2^2 = p(1 - p) I_p / M$ and $\|\partial_j f_m\|_1 = 2 p(1 - p) I_p / M$, so $\|\partial_j f_m\|_2 / \|\partial_j f_m\|_1 = (4 p(1 - p) I_p / M)^{-1/2}$. Thus there is an absolute constant $K > 0$ such that
$$h^{(m)}(p)(1 - h^{(m)}(p)) \le K p(1 - p) \log\left(\frac{1}{p(1 - p)}\right) \cdot \frac{I_p}{1 + \frac{1}{2} \log\left(\frac{M}{4 p(1 - p) I_p}\right)}.$$
On the compact interval $p \in [\lambda, p_1] \subset (0, 1)$, $p(1 - p) \log\frac{1}{p(1 - p)} \le e^{-1}$ and $4 p(1 - p) \le 1$. If $I_p \ge M^{1/2}$ then $\frac{I_p}{h^{(m)}(p)(1 - h^{(m)}(p))} \ge 4 M^{1/2}$; if $I_p < M^{1/2}$ then $\log(M / I_p) > \frac{1}{2} \log M$, giving
$$\frac{d}{dp} \ln \frac{h^{(m)}(p)}{1 - h^{(m)}(p)} = \frac{I_p}{h^{(m)}(p)(1 - h^{(m)}(p))} \ge c_1 \ln M$$
for a constant $c_1 > 0$ depending only on $K$ (for all sufficiently large $M$). Integrating from $\lambda$ to $p_1$ gives
$$h^{(m)}(\lambda) \le \frac{h^{(m)}(\lambda)}{1 - h^{(m)}(\lambda)} \le \frac{h^{(m)}(p_1)}{1 - h^{(m)}(p_1)} M^{-c_1 (p_1 - \lambda)} \le \frac{1 - \eta}{\eta} (N_m - 1)^{-c_1 (p_1 - \lambda)}.$$
Hence for $\delta = \frac{1}{2} c_1 (p_1 - \lambda) > 0$, we have $P_b(\lambda) = \lambda h^{(m)}(\lambda) \le N_m^{-\delta}$ for all sufficiently large $m$.

Now apply the binary $q = 2$ noisy-function inequality ([ASSY23, Thm. 14] / [AHO25, Thm. 4]) and the MacWilliams sign bound $Z_y(z) \le Z_0(z)$ for $z = 2^\lambda - 1 \in (0, 1)$:
$$\log_2 |C_m \cap B(y, w_m)| \le -w_m \log_2(2^\lambda - 1) + \log_2 Z_0(2^\lambda - 1) \le -w_m \log_2(2^\lambda - 1) + N_m^{1 - \delta}.$$
Dividing by $w_m$ yields
$$\frac{\log_2 \max_y |C_m \cap B(y, w_m)|}{w_m} \le -\log_2(2^\lambda - 1) + 2^{\log_2(N_m / w_m) - \delta \log_2 N_m}.$$
Whenever $\log_2(N_m / w_m) = o(\log_2 N_m)$, the second term vanishes as $m \to \infty$. Letting $\lambda \uparrow 1 - R$ proves part (a).

**(b) Unified linear regime for RM codes.** Let $1 \le w_m \le a(R) N$ with $\log_2(N / w_m) = o(\sqrt{m})$. Every subsequence of $m$ admits a further subsequence along which $w_m / N \to x \in [0, a(R)]$. If $x > 0$, then `[A, Claims 1–2]` (repaired by `[B]`) gives $\log_2 A_{\le w_m} / N \to F(x) = b(R) x$, hence $\log_2 A_{\le w_m} / w_m \to b(R)$ (and similarly for $\max_y |C \cap B(y, w_m)|$ and for $A_{w_m}$ when $D_m \mid w_m$). If $x = 0$, then $w_m / N \to 0$ with $\log_2(N / w_m) = o(\sqrt{m})$, so Claim 1 of `2026-12-13-codex-scheduled.md` (with part (a) above) gives the same limit $b(R)$. Since every subsequence has a sub-subsequence converging to $b(R)$, the full sequence converges to $b(R)$.

---

### 3. Proof of Claim 3 (Low-weight completion and plateau uniformity)

**(a) Exact leading constant on $2^{-d} \le x < 2^{1-d}$.**
Fix $d \ge 2$ and $x \in [2^{-d}, 2^{1-d})$, and put $e = \lfloor \log_2 \frac{1}{1 - 2^{d-1} x} \rfloor \ge 1$. Then $2^{1-d}(1 - 2^{-e}) \le x < 2^{1-d}(1 - 2^{-(e+1)})$.
By the **Kasami–Tokura theorem** [KT70], every nonzero codeword $f \in \mathrm{RM}(d, m)$ of relative weight $< 2^{1-d} = 2 d_{\min}/N$ has relative weight $2^{1-d}(1 - 2^{-\mu})$ for some positive integer $\mu$, and is affine-equivalent to one of two canonical forms:
- **Type 1** ($\mu \ge 1$, $2\mu \le m - d + 2$): $f = \mathbf{1}_A \cdot q$, where $A \subseteq \mathbb{F}_2^m$ is an affine subspace of codimension $d - 2$ (dimension $m' = m - d + 2$) and $q$ is a quadratic Boolean polynomial on $A$ of alternating-form rank $2\mu$ and weight fraction $\frac{1}{2}(1 - 2^{-\mu})$.
- **Type 2** ($2 \le \mu \le d$): $f = \mathbf{1}_B \cdot (L_1 \cdots L_\mu + L_{\mu+1} \cdots L_{2\mu})$, where $B \subseteq \mathbb{F}_2^m$ is an affine subspace of codimension $d - \mu$ and $L_1, \dots, L_{2\mu}$ are linearly independent affine forms on $B$.

Because $x < 2^{1-d}(1 - 2^{-(e+1)})$, every codeword counted in $A_{\le \lfloor xN \rfloor}(d, m)$ has $\mu \le e$ (or is $0$). We count both types for each fixed $1 \le \mu \le e$ as $m \to \infty$:
- *Type 1 count:* The number of codimension-$(d - 2)$ affine subspaces $A \subseteq \mathbb{F}_2^m$ is $2^{d-2} \binom{m}{d-2}_2 = \Theta_d(2^{(d-2)m})$, where $\binom{m}{k}_2$ denotes the Gaussian $2$-binomial coefficient. On $A \cong \mathbb{F}_2^{m'}$, by Dickson's theorem / Sloane–Berlekamp [SB70], a quadratic of rank $2\mu$ and weight fraction $\frac{1}{2}(1 - 2^{-\mu})$ is uniquely specified by choosing its radical $R \subseteq \mathbb{F}_2^{m'}$ of codimension $2\mu$ ($\binom{m'}{2\mu}_2 = \Theta_\mu(2^{2\mu m'})$ choices), a nondegenerate alternating bilinear form on $\mathbb{F}_2^{m'}/R \cong \mathbb{F}_2^{2\mu}$ ($|\mathrm{GL}(2\mu, 2)| / |\mathrm{Sp}(2\mu, 2)| = \Theta_\mu(1)$ choices), a linear functional vanishing on $R$ ($2^{2\mu}$ choices), and the unique constant term yielding weight $< \frac{1}{2} 2^{m'}$. For $\mu \ge 2$, $\operatorname{wt}(q) \ge \frac{3}{8}|A| > \frac{1}{4}|A|$, so $\operatorname{supp}(q)$ cannot lie inside a proper affine subspace $H \subset A$ (otherwise $q$ would factor as $\mathbf{1}_H \cdot L'$, forcing $\operatorname{wt}(q) \le \frac{1}{4}|A|$). Hence $A = \operatorname{aff}(\operatorname{supp}(f))$ and $q = f|_A$ are uniquely recovered from $f$ for $\mu \ge 2$, while for $\mu = 1$ ($f = \mathbf{1}_{A'}$ of codimension $d$), the exact count is $2^d \binom{m}{d}_2 = \Theta_d(2^{dm})$. Thus for every $\mu \ge 1$, the number of Type 1 codewords is
  $$N_{\text{Type 1}}(d, m, \mu) = \Theta_{d, \mu}\!\left(2^{(d - 2 + 2\mu) m}\right).$$
- *Type 2 count:* Specifying $B$ (codimension $d - \mu$) takes $2^{d - \mu} \binom{m}{d - \mu}_2 = \Theta_{d, \mu}(2^{(d - \mu)m})$ choices, and specifying the two codimension-$\mu$ affine subspaces $\{L_1 = \dots = L_\mu = 1\}$ and $\{L_{\mu+1} = \dots = L_{2\mu} = 1\}$ inside $B$ takes at most $(2^\mu \binom{m - d + \mu}{\mu}_2)^2 = O_{d, \mu}(2^{2\mu m})$ choices, giving at most $O_{d, \mu}(2^{(d + \mu) m})$ Type 2 codewords.

Since $d - 2 + 2\mu \ge d + \mu$ for all $\mu \ge 2$ (with equality at $\mu = 2$, where Type 1 and Type 2 coincide, and strict inequality for $\mu \ge 3$) and $d - 2 + 2\mu$ is strictly increasing in $\mu$, summing over $1 \le \mu \le e$ (plus the zero codeword) gives
$$A_{\le \lfloor xN \rfloor}(d, m) = \Theta_{d, e}\!\left(2^{(d - 2 + 2e) m}\right), \qquad \log_2 A_{\le \lfloor xN \rfloor}(d, m) = (d - 2 + 2e) m + O_{d, e}(1).$$
At $x = 2^{1-d}(1 - 2^{-e})$, Type 1 with $\mu = e$ already achieves exact weight $xN$ with count $\Theta_{d, e}(2^{(d - 2 + 2e)m})$, proving the exact-weight assertion as well.

**(b) Uniformity on compact subintervals of plateaus.**
Put $x_0 = 2^{-\ell}(1 - 2^{-e})$ and $x_1 = 2^{-\ell}(1 - 2^{-(e+1)}) - \delta \ge x_0$. For every $x \in [x_0, x_1]$, monotonicity of $A_{\le \lfloor xN \rfloor}$ gives
$$A_{\le \lfloor x_0 N \rfloor}(d, m) \le A_{\le \lfloor x N \rfloor}(d, m) \le A_{\le \lfloor x_1 N \rfloor}(d, m).$$
The lower bound at $x_0$ has $\log_2 A_{\le \lfloor x_0 N \rfloor} \ge e\binom{m}{s} - O_{d, \ell, e}(m^{s-1})$ (directly from the explicit template $H = (\prod_{i=1}^{\ell-1} y_i) \sum_{j=1}^e y_{\ell-1+j} z_j$), and Claim 2 of `2026-12-13-codex-scheduled.md` applied at the single point $x_1$ gives $\log_2 A_{\le \lfloor x_1 N \rfloor} \le e\binom{m}{s} + O_{d, \ell, e, \delta}(m^{s-1})$. Hence the error bound is uniform over all $x \in [x_0, x_1]$.

---

### 4. Proof of Claim 4 (All-degree level-$(d-1)$ formula and cubic matching criterion)

**(a) Generalization of Claim 4 to every $d \ge 3$.**
Fix $d \ge 3$ and an attainable relative weight $0 < x < 1/2$, with signed bias $\beta = 1 - 2x > 0$. Apply Claim 3 of `2026-12-13-codex-scheduled.md` (which holds for every $d \ge 3$):
1. *No effective cost-$d$ variable:* At cost $j = d$, every monomial containing a $z$-bit has cost at least $d$, so it can contain no other variable. Hence $H(y, z) = G(y) + \sum_{i \in S} z_i$. If $E(H) > 0$ then $S \ne \emptyset$, which forces $\Pr[H = 1] = 1/2$, contradicting $x < 1/2$. Thus $s_* \le d - 1$.
2. *Structure at cost $j = d - 1$:* Because $d \ge 3$, we have $2(d - 1) = 2d - 2 > d$. Therefore no monomial of a cost-$(d - 1)$ template $H(y, z)$ can contain two $z$-bits, and any monomial containing one $z$-bit can contain at most $d - (d - 1) = 1$ $y$-bit. Consequently, **every** valid cost-$(d - 1)$ template has the form
   $$H(y, z) = G(y) + \sum_{i=1}^{n_z} z_i P_i(y), \qquad \deg(G) \le d, \quad \deg(P_i) \le 1.$$
3. *Bias-doubling equivalence:* Averaging $(-1)^{H(y, z)}$ over $z \in \mathbb{F}_2^{n_z}$ kills every $y$ with $P(y) \ne 0$, leaving
   $$\beta = \mathbb{E}_{y, z}[(-1)^{H(y, z)}] = \mathbb{E}_y[\mathbf{1}_{\{P(y) = 0\}} (-1)^{G(y)}].$$
   Since $\beta > 0$, the common zero set $W = \{y \in \mathbb{F}_2^{n_y} : P_1(y) = \dots = P_{n_z}(y) = 0\}$ is nonempty. Choose $y_0 \in W$ and translate $y \mapsto y + y_0$, setting $\tilde{G}(y) = G(y + y_0)$ ($\deg \tilde{G} \le d$) and $\tilde{P}_i(y) = P_i(y + y_0)$. Each $\tilde{P}_i$ is now **homogeneous linear** ($\tilde{P}_i(0) = P_i(y_0) = 0$), and translation preserves linear relations among the $P_i$, so
   $$h := E(H) = \dim_{\mathbb{F}_2} \operatorname{span}\{P_1, \dots, P_{n_z}\} = \dim_{\mathbb{F}_2} \operatorname{span}\{\tilde{P}_1, \dots, \tilde{P}_{n_z}\} = \operatorname{codim}(\ker \tilde{P}).$$
   Hence $\Pr_y[P(y) = 0] = 2^{-h}$ and
   $$2^h \beta = \mathbb{E}_{y \in \ker \tilde{P}}[(-1)^{\tilde{G}(y)}] \in B_d,$$
   since $\tilde{G}|_{\ker \tilde{P}}$ is a degree-$\le d$ Boolean polynomial on $\ker \tilde{P} \cong \mathbb{F}_2^{n_y - h}$ (if $n_y = h$, $2^h \beta = 1 = \mathbb{E}[(-1)^0] \in B_d$).
4. *Converse:* If $2^i \beta \in B_d$ for an integer $i \ge 1$, witnessed by a degree-$\le d$ polynomial $G(y)$ on $n_y$ bits, define $H(y, y', z) = G(y) + \sum_{j=1}^i y'_j z_j$ on $n_y + 2i$ bits with $y, y'$ costing $1$ and $z$ costing $d - 1$. Then every monomial has cost $\le \max(d, 1 + (d - 1)) = d$, the bias is $\mathbb{E}[(-1)^G] \cdot 2^{-i} = \beta$ (so relative weight is $x$), and $E(H) = i$.
5. *Conclusion:* If $t_d(x) = \max\{i \in \mathbb{Z}_{\ge 0} : 2^i \beta \in B_d\} \ge 1$, Claim 3 gives $(s_*, e_*) = (d - 1, t_d(x))$, hence $\log_2 A_{xN}(d, m) = t_d(x)\binom{m}{d-1} + O_{d, x}(m^{d-2})$. If $t_d(x) = 0$, no cost-$(d - 1)$ template has $E(H) > 0$, so $s_* \le d - 2$ and Claim 3 gives $\log_2 A_{xN}(d, m) = O_{d, x}(m^{d-2}) = 0 \cdot \binom{m}{d-1} + O_{d, x}(m^{d-2})$.

**(b) Exact matching criterion via Kasami–Tokura.**
For any $d \ge 3$ and attainable $x \in (1/4, 1/2)$, Claim 2 (with $\ell = 1, s = d - 1$) gives $\log_2 A_{\le xN}(d, m) = e(x)\binom{m}{d-1} + O_{d, x}(m^{d-2})$ where $e(x) = \lfloor \log_2(1/\beta) \rfloor \ge 1$. Since $2^{e(x)} \beta \in (1/2, 1]$ and $2^{e(x)+1} \beta > 1$, we have $t_d(x) \le e(x)$, with equality $t_d(x) = e(x)$ if and only if $2^{e(x)} \beta \in B_d$.

Now by Kasami–Tokura [KT70], a Boolean polynomial of degree $\le d$ has relative weight $p < 2^{1-d}$ (equivalently signed bias $\gamma = 1 - 2p \in (1 - 2^{2-d}, 1]$) if and only if $p = 0$ ($\gamma = 1$) or $p = 2^{1-d}(1 - 2^{-\mu})$ ($\gamma = 1 - 2^{2-d} + 2^{2-d-\mu}$) for some integer $\mu \ge 1$, where every such weight is attained by the Type 1 polynomial $x_1 \cdots x_{d-2}(x_{d-1} x_d + \dots + x_{d-3+2\mu} x_{d-2+2\mu})$. Hence
$$B_d \cap (1 - 2^{2-d}, 1] = \{1\} \cup \left\{1 - 2^{2-d} + 2^{2-d-\mu} : \mu \in \mathbb{Z}_{\ge 1}\right\}.$$
For $d = 3$, $1 - 2^{2-3} = 1/2$, so **every** normalized bias $2^{e(x)} \beta \in (1/2, 1]$ falls inside the Kasami–Tokura window $(1/2, 1]$. This yields the exact iff criterion in Claim 4(b).

---

### 5. Proof of Claim 5 (All-degree exact-vs-cumulative phase drop)

**(a) Full power-of-$m$ drop for every $d \ge 3$.**
Fix $d \ge 3$, put $M = 2^{d-1} \ge 4$, and define $k_d = \min\{k \in \mathbb{Z}_{\ge 1} : (1 - 1/M)^k < 1/2\}$.
1. *Bounds $3 \le k_d \le M - 1$:* At $k = 2$, $(1 - 1/M)^2 \ge (3/4)^2 = 9/16 > 1/2$, so $k_d \ge 3$. On the other hand, $(1 + \frac{1}{n})^n$ is strictly increasing in $n \ge 1$, so $(1 - 1/M)^{M-1} = (1 + \frac{1}{M-1})^{-(M-1)}$ is strictly decreasing in $M \ge 4$. Hence for all $M \ge 4$,
   $$\left(1 - \frac{1}{M}\right)^{M-1} \le \left(\frac{3}{4}\right)^3 = \frac{27}{64} < \frac{1}{2},$$
   which proves $k_d \le M - 1$.
2. *Window placement:* By minimality of $k_d$, $(1 - 1/M)^{k_d - 1} \ge 1/2$. Setting $\beta_d = (1 - 1/M)^{k_d}$ and $x_d = (1 - \beta_d)/2$, we have
   $$\frac{1 - 1/M}{2} \le \beta_d < \frac{1}{2},$$
   so $x_d \in (1/4, 1/4 + 2^{-d}]$, $e(x_d) = \lfloor \log_2(1/\beta_d) \rfloor = 1$, $4 \beta_d \ge 2(1 - 1/M) \ge 3/2 > 1$, and
   $$1 - 2^{2-d} = 1 - \frac{2}{M} < 1 - \frac{1}{M} \le 2\beta_d < 1.$$
   Thus $2\beta_d$ lies strictly inside the Kasami–Tokura window $(1 - 2^{2-d}, 1)$, while $2^i \beta_d > 1$ for all $i \ge 2$.
3. *Modular exclusion of $2\beta_d \in B_d$:* Suppose for contradiction that $2\beta_d \in B_d$. By Claim 4(b), there exists an integer $\mu \ge 1$ such that
   $$\frac{(M - 1)^{k_d}}{M^{k_d} / 2} = 2\beta_d = 1 - \frac{2}{M} + \frac{2}{M \cdot 2^\mu} = \frac{(M/2 - 1) 2^\mu + 1}{M \cdot 2^{\mu - 1}}.$$
   Because $M = 2^{d-1} \ge 4$ is a power of $2$ and $\mu \ge 1$, both numerators $(M - 1)^{k_d}$ and $(M/2 - 1) 2^\mu + 1$ are **odd**, so both fractions are in lowest terms. Equating denominators yields $2^\mu = M^{k_d - 1}$, and equating numerators yields
   $$(M - 1)^{k_d} = (M/2 - 1) M^{k_d - 1} + 1.$$
   Since $k_d \ge 3$, $M^2$ divides $M^{k_d - 1}$, so reducing modulo $M^2$ gives
   $$(-1)^{k_d} + (-1)^{k_d - 1} k_d M \equiv (M - 1)^{k_d} \equiv 1 \pmod{M^2}.$$
   - If $k_d$ is odd, reducing modulo $M$ gives $-1 \equiv 1 \pmod M$, impossible for $M \ge 4$.
   - If $k_d$ is even, we obtain $1 - k_d M \equiv 1 \pmod{M^2}$, so $M \mid k_d$, contradicting $1 \le k_d \le M - 1$.

   Therefore $2\beta_d \notin B_d$, hence $t_d(x_d) = 0$.
4. *Attainability and conclusion:* The XOR of $k_d$ disjoint degree-$d$ monomials $G_{d, k_d} = \sum_{a=1}^{k_d} \prod_{b=1}^d x_{a, b}$ (on $d k_d$ bits) has signed bias $(1 - 2^{1-d})^{k_d} = \beta_d$ and relative weight $x_d$. Applying Claim 2 of `2026-12-13-codex-scheduled.md` (with $\ell = 1, s = d - 1, e = 1$) and our Claim 4(a) (with $t_d(x_d) = 0$) yields
   $$\log_2 A_{\le x_d N}(d, m) = \binom{m}{d-1} + O_d(m^{d-2}), \qquad \log_2 A_{x_d N}(d, m) = O_d(m^{d-2}).$$
   For $d = 3$, $M = 4$, $k_3 = 3$, $\beta_3 = (3/4)^3 = 27/64$, and $x_3 = 37/128$ on $9$ bits; since $G_{3, 3}$ has trivial translation stabilizer ($E(G_{3, 3}) = 9$), Claim 3 gives $s_* = 1$ and $e_* \ge 9$, so $\log_2 A_{(37/128)N}(3, m) = \Theta(m)$.

**(b) Multi-step plateau drop.**
For any $d \ge 3$ and integer $r \ge 0$, take $H_{d, r} = G_{d, k_d} + \sum_{j=1}^r y_j z_j$ on fresh bits. Its signed bias is $2^{-r} \beta_d$, so $x_{d, r} = (1 - 2^{-r} \beta_d)/2 \in (1/4, 1/2)$ is attainable, $e(x_{d, r}) = \lfloor \log_2(2^r / \beta_d) \rfloor = r + 1$, $2^r (2^{-r} \beta_d) = \beta_d \in B_d$, and $2^{r+1}(2^{-r} \beta_d) = 2\beta_d \notin B_d$ by part (a) (with $2^i \beta_d > 1$ for $i \ge 2$). Hence $t_d(x_{d, r}) = r = e(x_{d, r}) - 1$, and Claim 2 plus Claim 4(a) complete the proof.

---

## Verification

1. **Re-ran existing scripts** (both exited with code 0):
   - `python3 attempts/reed-muller-weight-distribution/code/referee_checks.py` — confirmed all finite $q = 2$ inequality checks, KLP words, valuation-$j$ and bit-1 gadgets, and small RM divisibility checks.
   - `python3 attempts/reed-muller-weight-distribution/code/weighted_templates.py` — confirmed all 1,024 / 8,388,608 template checks, 256 weight-24 words of $\mathrm{RM}(3, 6)$, 18,555 digit checks, and the 12-bit $175/512$ example.
2. **Independent verification script:** Wrote and ran `attempts/reed-muller-weight-distribution/code/verify_rm_weight_audit.py` (standard library only, exits 0 in ~1 s):
   - **[1] Claim 1 CLT & bit-1 gadget:** Verified exact standardized cutoff identity $(r - u - (m - u)/2)/(\sqrt{m - u}/2) = (2r - m - u)/\sqrt{m - u}$ and exact binomial CDF convergence against $\Phi(\Phi^{-1}(R) - c)$ at $m = 400$; verified by full truth-table evaluation for $m = 4, \dots, 13$ that the bit-1 gadget vanishes identically on the all-zero prefix block, has weight $2^{\lfloor m/2 \rfloor} + 2^{\lceil m/2 \rceil} - 2 \equiv 2 \pmod 4$, and satisfies $2r \ge m \iff r \ge \lceil m/2 \rceil$.
   - **[2] Disjoint-variable nonclassical lift & carries:** Verified directly via $(D+1)$-st additive derivatives in $\mathbb{T}$ that $Q = \sum_{j=0}^k 2^{-(j+1)} \prod_{a=1}^{D-j} X_{j, a}$ has nonclassical degree $\le D$ and carry-free binary digits for $1 \le D \le 4, 0 \le k < D$ (up to 8 variables), and checked 44,790 exact `Fraction` carry identities for depths $0 \dots 4$ and integer sums $0 \dots 5$.
   - **[3] Larger weighted templates & nontrivial stabilizer substitution:** Exhaustively checked $(d, s, n_y, n_z) \in \{(3, 2, 2, 2), (3, 2, 3, 2), (3, 2, 2, 3), (4, 3, 3, 2), (4, 2, 2, 2)\}$ (up to 65,536 templates each, including $n_z = 3$), verifying $x \ge 2^{-\ell}(1 - 2^{-e})$ in every case. Also tested the lower-bound substitution $H(y, z + T Q(u))$ with a **nontrivial** stabilizer $K = \{000, 111\}$ ($n_z = 3, E(H) = 2$), verifying by Möbius transform that all 256 words lie in $\mathrm{RM}(3, 7)$, are distinct, and have exact weight $48 = \frac{3}{8} \cdot 128$.
   - **[4] Kasami–Tokura & Sloane–Berlekamp:** Exhaustively enumerated $\mathrm{RM}(3, 4)$ (32,768 words; low weights $< 4$ are $\{0, 2\}$ with $A_2 = 120$) and $\mathrm{RM}(2, 5)$ (65,536 words; exact match with Sloane–Berlekamp $A_8 = 620, A_{12} = 13888$).
   - **[5] All-degree drop theorem (Claim 5):** Verified the 9-bit cubic $G_{3, 3}$ by full truth table (weight $37/128$, bias $27/64$, trivial stabilizer $E = 9$), verified the exact rational window and modular obstruction $(M - 1)^{k_d} \not\equiv 1 \pmod{M^2}$ for $d = 3, \dots, 16$ in exact `Fraction` arithmetic and modularly through $d = 100$, and checked the multi-step drop $e = r+1$ vs $t_d = r$ for $d = 3, \dots, 6$ and $r = 0, \dots, 4$.

What is **not** checked: the asymptotic external theorems (Talagrand / Kudekar et al., Samorodnitsky / ASSY23 / AHO25, Bhowmick–Lovett / BFHHL regularity and degree preservation, and Kasami–Tokura), and no Lean 4 formalization exists yet.

---

## Publication Triage (*IEEE T-IT* Rubric)

Evaluating the combined research package (`2026-12-12-codex-new-r1-h.md`, `2026-12-12-claude-opus-5-5-referee-weight-exponent.md`, `2026-12-13-codex-scheduled.md`, and the sharpenings in this audit) against `paper/MANUSCRIPT_STANDARDS.md`:

| Axis | Score (1–5) | Assessment |
|---|---|---|
| **Correctness & Rigor** | **4 / 5** *(informal)* / **Blocked** *(Lean gate)* | Every mathematical step is sound once `[K, Eq. (10)]` is backed by Talagrand + Area Theorem. However, zero Lean 4 formalization exists, and exact theorem/equation numbers in [K], [BL], [BF], and [KT70] have not yet been verified from full PDFs. |
| **Originality & Novelty** | **4 / 5** *(Part II + sharpenings)* / **3 / 5** *(Part I alone)* | Part I (tightness of Samorodnitsky's bound + shrinking-weight $o(\sqrt{m})$ extension) is clean and apparently new over [ASSY23], but uses standard MacWilliams positivity + subcube gluing. Part II (nonclassical digit-cost / carry-isolation reduction to weighted Boolean templates, exact binomial leading constants sharpening KLP 2012 across $[2^{-d}, 1/2]$, and the all-degree exact-vs-cumulative phase drop) introduces a genuinely new, reusable structural method. |
| **Significance & Scope** | **4 / 5** *(Part II + combined)* / **3 / 5** *(Part I alone)* | Resolves the constant-rate RM weight-exponent problem cleanly (and up to $\log_2(N/w) = o(\sqrt{m})$) and gives the first exact leading-order characterization of both cumulative and individual fixed-degree RM weight counts across the entire medium-weight range, revealing a sharp exact-vs-cumulative phase drop at every degree $d \ge 3$. |
| **Exposition** | **3 / 5** *(current attempt prose)* | `2026-12-13-codex-scheduled.md` is terse and omits proof roadmaps and several algebraic/citation verifications; substantial editorial expansion would be needed for a standalone manuscript. |

**Strongest Case for Rejection:**
1. *Mandatory Lean 4 gate not met (§1.6):* No Lean 4 file exists (neither a catalog statement nor `PaperProofs`). Formalizing even the new wrapper theorems cleanly requires specifying minimal, faithful Lean interfaces for published black-box inputs (BEC sharp threshold / $q=2$ noisy-function inequality for Part I; nonclassical polynomial regularity and degree preservation for Part II), which is nontrivial.
2. *Non-effective constants and heavy black-box machinery in Part II:* Unlike Kaufman–Lovett–Porat (2012), whose bounds are elementary and effective, Claims 2–4 inherit non-elementary tower/Ackermann-type constants $O_{d,x}(m^{s-1})$ from the nonclassical regularity lemma, do not cover moving weights $x_m \to 0$, and leave the exact template optimization in Claim 3 computationally intractable for general $(d, x)$.
3. *Part I thinness and remaining gap:* Part I's constant-rate tightness is a short observation built on [ASSY23] / [KKMPSU17], leaves the $\log_2(N/w) \sim c\sqrt{m}$ interval $[b(R_c), b(R)]$ open for $c > 0$, and relies on the $q = 2$ inequality whose cleanest standalone presentations ([Sam20], [AHO25]) are arXiv preprints (though [ASSY23, Thm. 14] / [HSS21] is published).
4. *Primary-source PDF audit incomplete:* Several cited equation/lemma numbers (`[K, Eq. (10)]`, `[BL, Lemmas 2.3, 2.9–2.11]`, `[BF, Thm. 4.1]`) have not yet been inspected directly in the full PDFs.

**Recommendation:** **`Hold / Do Not Paper` right now.** Do not open `paper/<slug>/` until (1) full PDF primary-source verification is completed for [K]/[KKMPSU17], [ASSY23]/[HSS21], [BL], [BF], and [KT70], and (2) the new theorems are formalized in Lean 4 under `lean/InfoTheory/PaperProofs/` (taking the published external theorems as explicitly documented hypotheses, per §1.6). Once those gates are cleared, the **fixed-degree package** (Claims 2–3 of `2026-12-13-codex-scheduled.md` + our Claims 3–5, optionally paired with the constant-rate/shrinking-weight results of `[A]` and our Claim 2) has genuine **Full-Paper Preprint** depth (Part I alone would only warrant a **Note Preprint**).

---

## Dead ends

- **Closing the $[b(R_c), b(R)]$ gap at $\log_2(N/w) \sim c\sqrt{m}$ ($c > 0$):** Tried tightening the lower bound via multiple subcubes of codimension $u + t$, larger subcubes of codimension $(c - \alpha)\sqrt{m}$, or KLP-type constructions $x_1 \cdots x_{u-1}(x_u + q)$. Multiple subcubes only decrease or preserve the inner rate $R_c$; larger subcubes defer the problem recursively back to total codimension $c\sqrt{m}$; KLP words give slope $R_c < b(R_c)$. On the upper-bound side, pushing $\lambda > 1 - R$ in Samorodnitsky's inequality crosses the BEC threshold so $N P_b(\lambda) = \Omega(N) \gg w$. Resolving the exact limit for $c > 0$ appears to require a genuinely new method beyond BEC capacity + subcube restriction.
- **Unbounded gap $e(x) - t_3(x) \to \infty$ for cubics via Kasami–Tokura alone:** For $G_{3, k}$ with $k \ge 5$ (e.g., $k = 5$, $\beta_5 = 243/1024$, $e = 2$), Kasami–Tokura excludes $4\beta_5 = 243/256 \in (1/2, 1)$ (showing $t_3 \le 1 < 2$), but $2\beta_5 = 243/512 < 1/2$ corresponds to weight $p = 269/1024 \in (1/4, 5/16)$, which falls outside Kasami–Tokura ($< 1/4$) and requires inspecting the full Kasami–Tokura–Azumi [KTA76] classification ($< 5/16$). Without reading [KTA76] in full (or proving a higher-gap theorem for $B_3 \cap (0, 1/2)$), we only prove $e - t_d \ge 1$ (and $t_d = 0$ at $e = 1$), leaving $e(x) - t_d(x) \ge 2$ open here.
- **Dropping by more than one power of $m$ (e.g., from $\binom{m}{d-1}$ all the way to $\Theta(m)$ for $d \ge 4$):** Our Claim 5(a) proves $\log_2 A_{x_d N}(d, m) = O_d(m^{d-2})$ at $x_d$, a drop of at least one full power of $m$ for every $d \ge 3$. For $d = 3$, $O(m^{d-2}) = O(m)$ is automatically linear. For $d \ge 4$, ruling out cost-$(d-2)$ templates ($s_* = d - 2$) would require ruling out $H(y, z) = G(y) + z \cdot P(y)$ with **quadratic** $P_i(y)$ (and for $d = 4$, quadratic $z$-terms $z_i z_j$ are also allowed at cost $s = 2$ since $2s = 4 \le d$, though ruled out for $x < 1/4$ — at $x_4 \in (1/4, 5/16)$, $2s = 4$ IS allowed!). Hence proving $s_* = 1$ for $d \ge 4$ needs a structural analysis of quadratic-coefficient templates beyond the linear-kernel argument of Claim 4(a).

## References

- Prior attempts consulted:
  - `2026-12-12-codex-new-r1-h.md` (`[A]`)
  - `2026-12-12-claude-opus-5-5-referee-weight-exponent.md` (`[B]`)
  - `2026-12-13-codex-scheduled.md` (primary target of this audit)
- Primary literature (note: inspected via web search summaries and cross-checked mathematically; full PDFs of `[KKMPSU17]`, `[BL]`, `[BF]`, `[KT70]`, `[KTA76]` should be verified directly before any manuscript drafting):
  - `[Tal94]` M. Talagrand, "On Russo's approximate zero-one law," *Ann. Probab.*, vol. 22, no. 3, pp. 1576–1587, 1994, Theorem 1.5.
  - `[KKMPSU17]` S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu, and R. Urbanke, "Reed–Muller codes achieve capacity on erasure channels," *IEEE Trans. Inf. Theory*, vol. 63, no. 7, pp. 4298–4316, 2017 (arXiv:1601.04689).
  - `[Sam20]` A. Samorodnitsky, "An improved bound on $\ell_q$ norms of noisy functions," arXiv:2010.02721v1, 2020.
  - `[ASSY23]` E. Abbe, O. Sberlo, A. Shpilka, and M. Ye, "Reed–Muller codes," *Found. Trends Commun. Inf. Theory*, vol. 20, no. 1–2, pp. 1–156, 2023, Obs. 1, Thm. 14, Cor. 6, Prop. 9.
  - `[AHO25]` O. S. Abawonse, J. Hązła, and R. O'Donnell, "Generalized Samorodnitsky noisy function inequalities, with applications to error-correcting codes," arXiv:2508.06940v1, 2025, Thm. 4.
  - `[KT70]` T. Kasami and N. Tokura, "On the weight structure of Reed–Muller codes," *IEEE Trans. Inf. Theory*, vol. 16, no. 6, pp. 752–759, 1970.
  - `[SB70]` N. J. A. Sloane and E. R. Berlekamp, "Weight enumerator for second-order Reed–Muller codes," *IEEE Trans. Inf. Theory*, vol. 16, no. 6, pp. 745–751, 1970.
  - `[KTA76]` T. Kasami, N. Tokura, and S. Azumi, "On the weight enumeration of weights less than $2.5d$ of Reed–Muller codes," *Inform. Control*, vol. 30, no. 4, pp. 380–395, 1976.
  - `[KLP12]` T. Kaufman, S. Lovett, and E. Porat, "Weight distribution and list-decoding size of Reed–Muller codes," *IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2689–2696, 2012.
  - `[TZ12]` T. Tao and T. Ziegler, "The inverse conjecture for the Gowers norm over finite fields in low characteristic," *Ann. Comb.*, vol. 16, pp. 121–188, 2012, Lemma 1.7.
  - `[BF]` A. Bhattacharyya, E. Fischer, H. Hatami, P. Hatami, and S. Lovett, "Every locally characterized affine-invariant property is testable," *Proc. ACM STOC*, 2013 (arXiv:1212.3849), Thm. 4.1.
  - `[BL]` A. Bhowmick and S. Lovett, "List decoding Reed–Muller codes over small fields," *Proc. ACM STOC*, 2015 / *IEEE Trans. Inf. Theory*, 2018 (arXiv:1407.3433), Lemmas 2.3, 2.9–2.11.
  - `[KS26]` M. M. Khodabandeh and I. Shinkar, "On sampling lower bounds for polynomials," ECCC TR26-066 / FOCS 2026 (checked for overlap: addresses TV distance of low-degree polynomial samplers from $\mathrm{Ber}(1/3)^{\otimes n}$ and bias separation from non-dyadic values, not RM exact weight exponents).

**Novelty check:** Web searches (Dec 2026) across arXiv, ECCC, and IEEE T-IT literature for constant-rate RM sublinear weight exponents, exact leading binomial constants for fixed-degree RM weight distributions, and exact-vs-cumulative weight drops at general degree $d \ge 3$ found no prior statement of Claim 3 of `2026-12-13-codex-scheduled.md` (weighted-template / translation-stabilizer characterization) or our Claims 3–5 (exact low-weight completion in this unified framework, all-degree $t_d(x)$ characterization, exact cubic matching iff criterion, and all-degree $x_d$ phase-drop family). Claim 3(a) itself follows directly from the classical classifications of `[KT70]` and `[SB70]`, while our Claim 2(a) is a clean consequence of `[Tal94]` + `[ASSY23]`/`[AHO25]`.
