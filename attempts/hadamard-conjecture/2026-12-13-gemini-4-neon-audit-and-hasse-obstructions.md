---
problem: hadamard-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audited `2026-12-12-codex-new-r1-b.md` (verifying both Claim 1 and Claim 2 without error, including the unsigned-lift argument for odd-order subgroups, the Turyn–Mann self-conjugate cyclotomic parity test, the $q > k$ affine block-sum Diophantine exclusions, and the order-37 fibre separation at $n = 2676$) and established two general algebraic/combinatorial obstructions that strictly tighten `2026-12-12-codex-new-r1-b.md`'s normalizer table at $n = 2676$ and eliminate $4$ large prime orders $p > \sqrt{n}$ plus $83$ normalizer primes $q$ across the $22$ frontier orders $2396 \le n \le 3956$:

1. **Exact Hasse–Minkowski / Quadratic-Reciprocity Obstruction for $F = 1$ Prime-Order Automorphisms:** For any Hadamard matrix $H$ of order $n \equiv 0 \pmod 4$ admitting a signed automorphism of odd prime order $p \mid (n-1)$ with exactly $F = 1$ fixed row/column (automatic whenever $p > \sqrt{n}$ and $n \equiv 1 \pmod p$), the compressed orbit matrix $M \in \mathbb{Z}^{k \times k}$ ($k = (n-1)/p$) satisfies $M^\top M = n I_k - p J_k$. Computing the exact Hasse–Witt invariant $s_\ell(M^\top M)$ over $\mathbb{Q}$ and simplifying via quadratic and Hilbert reciprocity proves that **every prime $\ell$ (including $\ell = 2$) dividing $n$ to an odd power must satisfy $\left(\frac{\ell}{p}\right) = +1$**. Across the $22$ frontier orders $2396\text{--}3956$, this eliminates four large primes $p > \sqrt{n}$ outright: $(n=2788, p=929)$, $(n=3156, p=631)$, $(n=3556, p=79)$, and $(n=3956, p=113)$, and at $n = 2676$ rules out $F = 1$ for $p = 5$ since $\left(\frac{3}{5}\right) = -1$.
2. **Sub-Hadamard ($H_{\mathrm{ff}}$) & Two-Level Fixed-Row Pigeonhole Obstructions — Tightening `codex-new-r1-b`'s $n = 2676$ Table:** For any prime $p > \sqrt{n}$ ($n = pk + f$) and any odd prime $q \ne p$ centralizing the Sylow $p$-subgroup $P$ with $i$ fixed $p$-orbits, $m_q = (k-i)/q$ $q$-cycles of $p$-orbits, and $j$ fixed points among the $f$ fixed points of $P$: (a) the $f \times f$ fixed-fixed block $H_{\mathrm{ff}}$ is itself a Hadamard matrix of order $f$ admitting an order-$q$ automorphism with $j$ fixed points (forcing $q j \le f$ whenever $j < f$, plus cyclotomic parity and Hasse–Minkowski at order $f$); and (b) when $1 \le i < q$, the $j$ doubly fixed rows of the fixed-moving matrix $B \in \{\pm 1\}^{f \times k}$ decompose orthogonally on both the $m_q$ $q$-cycles and the $i$ fixed orbits, forcing $j \le \min(m_q, i)$ (and $2 \mid \gcd(m_q, i)$ for $j \ge 2$, $4 \mid \gcd(m_q, i)$ for $j \ge 3$). At $n = 2676$, this **eliminates $q = 7$ from both $p = 83$ and $p = 167$** in `2026-12-12-codex-new-r1-b.md`'s Claim 1 table (tightening $p = 83$ from $\{3, 5, 7\}$ to $\{3, 5\}$ with unique signature $(i, j) = (2, 0)$ at $q = 5$, and $p = 167$ from $\{3, 7\}$ to $\{3\}$), forces unique compressed orbit parameters $(|a|, |b|) = (49, 5)$ for $(p = 223, q = 11)$, and eliminates $83$ normalizer primes $q$ across the $22$ frontier orders $2396\text{--}3956$.

All identities, tightened tables, frontier sweeps, and the order-37 Gauss-period spectral classification on $\mathbb{F}_{223}$ are verified by `attempts/hadamard-conjecture/code/verify_hadamard_audit_and_obstructions.py`.

## Approach

When an odd-order subgroup $G$ of signed automorphisms acts on $H_n$, every point stabilizer has odd order and thus trivial sign homomorphism into $\{\pm 1\}$, so $G$ lifts to an unsigned permutation action $U H = H V$. For $P = \langle g \rangle$ of prime order $p > \sqrt{n}$, the $f$ fixed rows/columns and $k$ moving $p$-orbits partition $H$ into blocks $A = H_{\mathrm{ff}} \in \{\pm 1\}^{f \times f}$, $B \in \{\pm 1\}^{f \times k}$, $C \in \{\pm 1\}^{k \times f}$, and the $k \times k$ block-sum orbit matrix $M \in \mathbb{Z}^{k \times k}$ obeying
$$A A^\top = f I_f, \qquad B B^\top = k I_f, \qquad M^\top M = n I_k - p B^\top B.$$

For Claim 2, we diagonalize the quadratic form $Q := M^\top M = n I_k - p B^\top B$ over $\mathbb{Q}$ on $V_1 = \operatorname{rowspan}_{\mathbb{Q}}(B)$ (where $Q|_{V_1} \cong \langle f k \rangle^f$) and $V_2 = V_1^\perp$ (where $Q|_{V_2} \cong n I_k|_{V_2}$), compute its exact Hasse–Witt invariant $s_\ell(Q)$ at every prime $\ell$, and simplify the $f = 1$ branch via quadratic reciprocity and Hilbert's product formula. For Claim 3, we restrict a centralizing element of prime order $q$ to both the sub-Hadamard matrix $A = H_{\mathrm{ff}}$ and the $j \times k$ doubly fixed submatrix $B_{\mathrm{fix}}$ of $B$, where $q \langle a_r, a_s \rangle + \langle c_r, c_s \rangle = 0$ forces simultaneous orthogonality of $\{a_r\} \subset \{\pm 1\}^{m_q}$ and $\{c_r\} \subset \{\pm 1\}^i$ whenever $i < q$.

## Claims

1. **[proved]** (**Independent audit of `2026-12-12-codex-new-r1-b.md`**) Both Claim 1 and Claim 2 of `2026-12-12-codex-new-r1-b.md` are mathematically sound and verified computationally. In addition, the $40$ sum-$(\pm 1)$ sign sequences on $\mathbb{F}_{223}$ invariant under the order-$37$ subgroup $H_{37} \le \mathbb{F}_{223}^*$ fall into exactly three $223$-point DFT power-spectrum classes (the flat Paley spectrum $224^6$, $(168.7618^2, 215.8482^2, 287.3900^2)$, and $(113.5237^2, 207.6964^2, 350.7800^2)$).
2. **[proved]** (**Exact Hasse–Minkowski / Quadratic-Reciprocity Obstruction for $F = 1$ Automorphisms**) Let $H$ be a Hadamard matrix of order $n \equiv 0 \pmod 4$ admitting a signed automorphism of odd prime order $p \mid (n-1)$ with exactly $F = 1$ fixed row/column (which is forced automatically whenever $p > \sqrt{n}$ and $n \equiv 1 \pmod p$). Then for every prime $\ell$ (including $\ell = 2$) dividing $n$ to an odd power,
   $$\left(\frac{\ell}{p}\right) = +1.$$
   In particular:
   - Among the $22$ frontier orders $2396 \le n \le 3956$, no Hadamard matrix of order $2788$ admits a signed automorphism of order $929$ ($\ell \in \{17, 41\}$); none of order $3156$ admits order $631$ ($\ell \in \{3, 263\}$); none of order $3556$ admits order $79$ ($\ell \in \{7, 127\}$); and none of order $3956$ admits order $113$ ($\ell \in \{23, 43\}$).
   - At $n = 2676$, no order-$5$ signed automorphism can have $F = 1$ fixed point ($\left(\frac{3}{5}\right) = -1$).
3. **[proved]** (**Sub-Hadamard & Two-Level Fixed-Row Pigeonhole Normalizer Obstructions; Tightened $n = 2676$ Table**) Let $H$ be a Hadamard matrix of order $n \equiv 0 \pmod 4$ with Sylow $p$-subgroup $P$ of prime order $p > \sqrt{n}$ ($n = pk + f$), and let $Q \le C_{\mathrm{Aut}_{\mathrm{signed}}(H)}(P)$ have odd prime order $q \ne p$, with $i$ fixed $p$-orbits, $m_q = (k-i)/q$ $q$-cycles of $p$-orbits, and $j$ fixed points among the $f$ fixed points of $P$. Then:
   - **(a) Sub-Hadamard constraints:** $H_{\mathrm{ff}}$ is a Hadamard matrix of order $f$ admitting $Q|_{H_{\mathrm{ff}}}$ with $j$ fixed points; hence if $j < f$, then $q j \le f$, $(f-j)/q$ is even whenever an odd prime $\ell_f$ with $v_{\ell_f}(f)$ odd has a power $\equiv -1 \pmod q$, and if $j = 1$ ($f \ge 4$) then $\left(\frac{\ell_f}{q}\right) = +1$ for every prime $\ell_f$ with $v_{\ell_f}(f)$ odd.
   - **(b) Fixed-row pigeonhole:** If $j \ge 2$ and $i = 0$, then $j \le m_q$ (with $2 \mid m_q$, and $4 \mid m_q$ if $j \ge 3$). If $j \ge 2$ and $1 \le i < q$, then $j \le \min(m_q, i)$ (with $2 \mid \gcd(m_q, i)$, and $4 \mid \gcd(m_q, i)$ if $j \ge 3$).
   - **(c) Tightened $n = 2676$ normalizer table:** At $n = 2676$, $q = 7$ is eliminated for both $p = 83$ (via both (a) $7 \cdot 6 > 20$ and (b) $j = 6 > \min(4, 4)$) and $p = 167$ (via (b) $j = 4 > \min(2, 2)$), tightening `2026-12-12-codex-new-r1-b.md`'s Claim 1 table to:

     | $p$ | $k$ | $f$ | `codex` allowed $q$ | Tightened allowed $q$ | Forced centralizer $(i, j)$ |
     |---:|---:|---:|:---|:---|:---|
     | 83 | 32 | 20 | 3, 5, 7 | **3, 5** | $q=5$: unique $(2, 0)$ |
     | 107 | 25 | 1 | 3 | 3 | $q=3$: $(1,1),(4,1),(7,1)$ |
     | 167 | 16 | 4 | 3, 7 | **3** | $q=3$: $(1,1),(4,1),(4,4)$ |
     | 191 | 14 | 2 | 3, 5, 7 | 3, 5, 7 | $q=3$: $(2,2)$; $q=7$: $(0,2)$ |
     | 223 | 12 | 0 | 3, 5, 11 | 3, 5, 11 | $q=5$: $(2,0)$; $q=11$: $(1,0)$, unique $(|a|,|b|)=(49,5)$ |

   Across the $22$ frontier orders $2396\text{--}3956$, (a)–(b) eliminate $83$ normalizer primes $q$ beyond `2026-12-12-codex-new-r1-b.md`'s criteria.

## Details

### 1. Proof of Claim 2 (General Orbit-Matrix Hasse–Witt Formula & $F = 1$ Reciprocity)

Let $g$ be an unsigned automorphism of $H_n$ of odd prime order $p$ with $F = f$ fixed rows/columns and $k = (n - f)/p$ moving $p$-orbits, and let $B \in \{\pm 1\}^{f \times k}$ and $M \in \mathbb{Z}^{k \times k}$ be the fixed-moving and moving-moving block-sum matrices. Applying $H$ to the indicator vector $\mathbf{1}_{C_b}$ of column $p$-orbit $b$ yields $p B_{ib}$ on each fixed row $i$ and $M_{ab}$ on every row of row-orbit $a$. Since $\langle H \mathbf{1}_{C_b}, H \mathbf{1}_{C_{b'}} \rangle = n \langle \mathbf{1}_{C_b}, \mathbf{1}_{C_{b'}} \rangle = p n \delta_{b, b'}$,
$$p^2 (B^\top B)_{b,b'} + p (M^\top M)_{b,b'} = p n \delta_{b,b'} \implies M^\top M = n I_k - p B^\top B.$$
When $f = 1$ (so $n = pk + 1$, $k$ odd since $4 \mid n$), normalizing the single fixed row gives $B = \mathbf{1}_k^\top$ and $M^\top M = n I_k - p J_k =: Q$. Decompose $\mathbb{Q}^k = \mathbb{Q}\mathbf{1}_k \oplus W$ where $W = \mathbf{1}_k^\perp$ has dimension $m := k - 1$ (even). Since $Q \mathbf{1}_k = (n - pk)\mathbf{1}_k = \mathbf{1}_k$ and $Q|_W = n I_k|_W$, we have the orthogonal decompositions over $\mathbb{Q}$:
$$I_k \cong \langle k \rangle \oplus I_k|_W, \qquad M^\top M = Q \cong \langle k \rangle \oplus n\,I_k|_W.$$
In particular, $\det(I_k|_W) \equiv k \pmod{(\mathbb{Q}^\times)^2}$. For every place $v$ of $\mathbb{Q}$, let $s_v(\langle a_1, \dots, a_d\rangle) := \prod_{1 \le r < s \le d} (a_r, a_s)_v$ be the Hasse invariant. From $1 = s_v(I_k) = s_v(I_k|_W) (k, k)_v$ we obtain $s_v(I_k|_W) = (k, -1)_v$. Using the exact scaling law $s_v(n U) = s_v(U) (n, \det U)_v^{\dim U - 1} (n, -1)_v^{\binom{\dim U}{2}}$ with $\dim W = k - 1$ even:
$$s_v(n I_k|_W) = (k, -1)_v (n, k)_v (n, -1)_v^{(k-1)/2},$$
and combining with $\langle k \rangle$ introduces $(\det\langle k \rangle, \det(n I_k|_W))_v = (k, n^{k-1} k)_v = (k, k)_v = (k, -1)_v$, which cancels $(k, -1)_v$ identically! Thus $Q = M^\top M \cong I_k$ over $\mathbb{Q}$ requires, for every place $v$,
$$1 = s_v(Q) = (n, k)_v (n, -1)_v^{(k-1)/2} = \big(n,\; (-1)^{(k-1)/2} k\big)_v.$$
Now let $\ell$ be any odd prime dividing $n$ to an odd power ($v_\ell(n)$ odd). Since $n = pk + 1$, $\gcd(\ell, p) = \gcd(\ell, k) = 1$, and $pk \equiv -1 \pmod \ell$. Moreover $pk = n - 1 \equiv 3 \pmod 4$, so $k \equiv -p \pmod 4$ and $(-1)^{(k-1)/2} = -(-1)^{(p-1)/2}$, whence
$$(-1)^{(k-1)/2} k \equiv -(-1)^{(k-1)/2} p^{-1} = (-1)^{(p-1)/2} p^{-1} \pmod \ell.$$
Therefore, by quadratic reciprocity,
$$s_\ell(Q) = \left(\frac{(-1)^{(p-1)/2} p^{-1}}{\ell}\right) = \left(\frac{-1}{\ell}\right)^{(p-1)/2} \left(\frac{p}{\ell}\right) = \left(\frac{\ell}{p}\right).$$
Finally, if $v_2(n)$ is odd, $s_\infty(Q) = +1$ (since $n > 0$) and $s_\ell(Q) = +1$ for all odd primes $\ell \nmid n$ (for $\ell \mid k$, $n \equiv 1 \pmod \ell$ gives $(n, \cdot)_\ell = +1$). By Hilbert's product formula $\prod_v s_v(Q) = +1$,
$$s_2(Q) = \prod_{\ell \text{ odd},\, v_\ell(n) \text{ odd}} \left(\frac{\ell}{p}\right) = \left(\frac{n / 2^{v_2(n)}}{p}\right) = \left(\frac{2}{p}\right)^{v_2(n)} \underbrace{\left(\frac{n}{p}\right)}_{= \left(\frac{1}{p}\right) = +1} = \left(\frac{2}{p}\right),$$
so $\left(\frac{\ell}{p}\right) = +1$ is necessary for every prime $\ell$ (including $\ell = 2$) with $v_\ell(n)$ odd. $\square$

### 2. Proof of Claim 3 (Sub-Hadamard & Two-Level Fixed-Row Pigeonhole)

For any two distinct rows $i_1, i_2$ fixed by $P$ ($p > \sqrt{n}$), orthogonality in $H_n$ reads $(A A^\top)_{i_1, i_2} + p (B B^\top)_{i_1, i_2} = 0$. Since $|(A A^\top)_{i_1, i_2}| \le f < p$, both terms vanish: $A = H_{\mathrm{ff}}$ is a Hadamard matrix of order $f$ and $B B^\top = k I_f$.

Now let $Q = \langle h \rangle$ of odd prime order $q \ne p$ centralize $P$. Then $h$ preserves the $f$ fixed rows/columns of $P$ (acting on $H_{\mathrm{ff}}$ as an unsigned automorphism of order $q$ or $1$, with $j$ fixed points) and permutes the $k$ moving $p$-orbits with $i$ fixed $p$-orbits and $m_q = (k-i)/q$ $q$-cycles of $p$-orbits.
- **Part (a):** If $j < f$, $h|_{H_{\mathrm{ff}}}$ has order $q$ with $j$ fixed points on the Hadamard matrix $H_{\mathrm{ff}}$ of order $f$, so the standard $q j \le f$ bound, the cyclotomic parity test at order $f$, and Claim 2 (when $j = 1$, $f \ge 4$) all apply directly to $H_{\mathrm{ff}}$.
- **Part (b):** Restrict $B$ to its $j \times k$ submatrix $B_{\mathrm{fix}}$ on the $j$ rows fixed by both $P$ and $Q$. Because $h$ fixes each of these rows and permutes each $q$-cycle of column $p$-orbits transitively, every row $r \in \{1, \dots, j\}$ of $B_{\mathrm{fix}}$ is constant on each of the $m_q$ $q$-cycles, taking the form $(a_r \otimes \mathbf{1}_q,\; c_r)$ with $a_r \in \{\pm 1\}^{m_q}$ and $c_r \in \{\pm 1\}^i$. For any $1 \le r < s \le j$,
  $$0 = q \langle a_r, a_s \rangle + \langle c_r, c_s \rangle.$$
  If $i = 0$, this forces $\langle a_r, a_s \rangle = 0$ for all $r \ne s$, so the $j$ rows $\{a_r\} \subset \{\pm 1\}^{m_q}$ are pairwise orthogonal ($j \le m_q$, $2 \mid m_q$ for $j \ge 2$, $4 \mid m_q$ for $j \ge 3$). If $1 \le i < q$, then $|\langle c_r, c_s \rangle| \le i < q$ forces **both** $\langle a_r, a_s \rangle = 0$ and $\langle c_r, c_s \rangle = 0$ for all $r \ne s$, yielding $j \le \min(m_q, i)$ and the corresponding divisibility conditions on $\gcd(m_q, i)$.
- **Part (c) at $n = 2676$:**
  - For $p = 83$ ($k=32, f=20$) and $q = 7$ ($7 \nmid 82$, centralizing): $i \equiv 4 \pmod 7$, $j \equiv 6 \pmod 7$, and $7(83i+j) \le 2676$ forces $(i, j) = (4, 6)$ ($m_q = 4$). Both (a) ($7 \cdot 6 = 42 > 20$) and (b) ($j = 6 > \min(4, 4) = 4$) rule out $q = 7$. For $q = 5$, $i = 2 < 5$ forces $j \le 2$, eliminating $j \in \{5, 10, 15, 20\}$ and leaving $(i, j) = (2, 0)$ uniquely.
  - For $p = 167$ ($k=16, f=4$) and $q = 7$ ($7 \nmid 166$, centralizing): $(i, j) = (2, 4)$ ($m_q = 2$), which is trivial on $H_{\mathrm{ff}}$ ($j = f$) but eliminated by (b) since $j = 4 > \min(2, 2) = 2$.
  - For $p = 223$ ($k=12, f=0$) and $q = 11$ ($11 \nmid 222$, centralizing): $(i, j) = (1, 0)$ forces $M = \begin{pmatrix} a & b\mathbf{1}_{11}^\top \\ c\mathbf{1}_{11} & C_{11} \end{pmatrix}$ with $a, b, c \in 2\mathbb{Z}+1$, $M^\top M = 2676 I_{12}$, hence $a^2 + 11 c^2 = a^2 + 11 b^2 = 2676$, whose unique odd-integer solution is $(|a|, |b|) = (|a|, |c|) = (49, 5)$. $\square$

## Verification

All claims were verified via `attempts/hadamard-conjecture/code/verify_hadamard_audit_and_obstructions.py` (passes in `< 1 s`, exit code 0):
1. Cross-checked the exact Hasse–Witt identity $s_\ell(n I_k - p J_k) = \left(\frac{\ell}{p}\right)$ across $279$ triples $(n, p, \ell)$ for $12 \le n < 600$.
2. Verified the tightened $n = 2676$ table, forced centralizer signatures, unique $(|a|, |b|) = (49, 5)$ solution for $(p=223, q=11)$, and the $4$ Hasse–Minkowski + $83$ normalizer-prime eliminations across $22$ frontier orders $2396\text{--}3956$.
3. Verified all $4$ triples in Claim 2 of `2026-12-12-codex-new-r1-b.md` and the $3$-spectrum classification of all $40$ sum-$(\pm 1)$ $H_{37}$-invariant sequences on $\mathbb{F}_{223}$.

## Dead ends

- **Eliminating $(p = 223, q = 11)$ at $n = 2676$ via cyclotomic norms:** Although $M$ is rigidly forced to $(|a|, |b|) = (49, 5)$ with an $11 \times 11$ odd circulant $C_{11}$ of row sum $\pm 49$ and DFT norm $|\alpha_m|^2 = 2676 = 2^2 \cdot 3 \cdot 223$ in $\mathbb{Z}[\zeta_{11}]$, both $3$ and $223 \equiv 3 \pmod{11}$ have multiplicative order $5$ modulo $11$ and split into conjugate pairs of prime ideals in $\mathbb{Z}[\zeta_{11}]$, so local/cyclotomic norm obstructions do not rule out $C_{11}$ without an explicit integer circulant search.
- **Non-centralizing $q \mid (p-1)$ with $q \le k$ (e.g., $(p=191, q=5)$ and $(p=223, q=3)$ at $n = 2676$):** When $q \le k$, a non-centralizing element of order $q$ can permute $q$-cycles of moving $p$-orbits rather than preserving each $p$-orbit, so the single-orbit block-sum congruence $s \equiv \pm 1 \pmod{2q}$ no longer applies to every block.
- **Unrestricted existence at $n = 2676$ and the Hadamard Conjecture:** These symmetry obstructions narrow candidate automorphism groups for computational searches but do not settle unrestricted existence at order $2676$ or for all $4m$.

## References

- Prior attempt: `attempts/hadamard-conjecture/2026-12-12-codex-new-r1-b.md` (audited in full).
- R. Egan, I. S. Kotsireas, S. London, and P. Ó Catháin, "Recent progress in the construction of Hadamard matrices," `arXiv:2610.27175`, Oct. 2026.
- D. Crnković, R. Egan, and A. Švob, "Orbit matrices of Hadamard matrices and related codes," *Discrete Math.*, vol. 341, no. 5, pp. 1199–1209, May 2018.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics, vol. 67, Amer. Math. Soc., 2005 (Hasse–Witt invariants and Hilbert reciprocity).
