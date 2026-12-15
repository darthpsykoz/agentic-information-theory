---
problem: mutually-unbiased-bases-composite
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In dimension ten, an infinite set of phase orders gives only the Best–Kharaghani triple, even allowing different orders on different rays. In particular, if two phase matrices use roots of order dividing $4m$ with $\gcd(m,30)=1$, no additional complex unit vector can be unbiased to the triple. In every dimension $d$, deleting the prime factors above $d$ from simultaneous root-of-unity phases preserves the whole MUB family. The unrestricted value of $N(10)$ remains open.

## Approach

Take one basis to $I$ and write the others as the adjoints of $A/\sqrt d$, with $A$ a phase matrix. For a quartet I tried to simplify all three matrices simultaneously while preserving
$$AA^*=dI,\qquad |(AB^*)_{jk}|^2=d \quad (A\ne B).$$
The second equation is a sum of $d(d-1)$ off-diagonal terms after removing the diagonal. Its length alone gives a poor cutoff for the primes involved. Instead, the deviations after deleting a prime sum to zero, and a norm argument controls their signs on average across field embeddings.

Write $\mu_s$ for the $s$th roots of unity. Deleting a prime $p$ from an entry means discarding its entire $p$-power factor in the unique decomposition into roots of coprime prime-power orders. All orders below refer to entries of the unscaled matrices in **one common coordinate gauge**. Independent row phases, row permutations, and simultaneous column phases and permutations preserve the problem.

## Claims

1. **[proved]** In any dimension $d\ge2$, for any number of MUBs represented simultaneously by roots of unity relative to $I$, deleting all primes $p>d$ preserves mutual unbiasedness. If $r\ge1$ phase matrices occur, existence implies existence with a common order at most
   $$\left(\prod_{p\le d,\ p\ \mathrm{prime}}p\right)4^{(rd-1)(d-1)}$$
   supported on primes at most $d$. In particular the root-of-unity quartet problem in dimension ten reduces to orders $2^a3^b5^c7^e\le210\cdot4^{261}$, an existence bound far too large for direct enumeration.
2. **[proved]** Consider a dimension-ten triple $(I,A,B)$ in this convention. Suppose its entries are roots of unity and **after deleting primes above ten** one of the following holds, allowing $A,B$ to be interchanged.
   - Both matrices have entries in $\mu_{4\cdot7^e}$ for some $e\ge0$.
   - $A$ is quaternary and each row of $B$ separately uses either $\mu_{2^a}$ or $\mu_{4\cdot3^b}$, with arbitrary nonnegative exponents that may vary by row.

   Then the **original** triple is equivalent to the Best–Kharaghani triple. Consequently it admits no additional unbiased unit vector, by Claim 2 of **2026-12-12-codex-new-r1-b.md**. These conditions on just two phase matrices suffice regardless of what alphabet, if any, is allowed for the fourth basis.

## Details

### Claim 1. Deletion and a finite order bound

Delete one prime $p>d$. Write the common order as $p^a m$, $a>0$, $p\nmid m$. For any Laurent polynomial over $\mathbb Z[\zeta_m]$ vanishing at a primitive $p^a$th root, its value at $1$ belongs to $p\mathbb Z[\zeta_m]$. Indeed, clear negative powers and divide by the monic $\Phi_{p^a}$, irreducible over $\mathbb Q(\zeta_m)$ by the coprime cyclotomic degree formula. Now use $\Phi_{p^a}(1)=p$.

For orthogonality, replace the primitive root by a variable and conjugation of the variable by inversion. The new inner product at $1$ is $pc$ with $c$ integral and every conjugate of $c$ bounded in modulus by $d/p<1$. Thus $c=0$ by the field norm.

For the cross equation the same argument gives, for a fixed row against the $d$ rows of the other matrix after deletion,
$$|s_j|^2=d+p c_j,\qquad \sum_j c_j=0.$$
The sum follows from orthogonality just proved. Every embedding $\sigma$ commutes with complex conjugation, so $1+\sigma(c_j)\ge1-d/p>0$. The product of these numbers over $\sigma$ is a positive rational integer. Their average is therefore at least one for each $j$. Summing over $j$ forces equality throughout, so equality in AM–GM gives $c_j=0$ for every $j$. Iterate.

For the quantitative bound, make the first row of the first matrix and the first column of each matrix all ones. There are $D=(rd-1)(d-1)$ free phases. Write the common order after deletion as $M$ and let $s=\operatorname{rad}(M)$. The powers $\zeta_M^k$, $0\le k<M/s$, form a basis over $\mathbb Q(\zeta_s)$ by the degree formula. Thus in each vanishing sum (row orthogonality or the off-diagonal cross sum), terms with the same value modulo $\mu_s$ sum to zero separately.

Preserve the ratios within each such group. In turns, with the original phase vector $\theta\in\mathbb R^D$, this means preserving $L\theta$, where each row of $L$ is a difference of two monomial exponent vectors from the same group. Each vector has at most four nonzero entries, all $\pm1$, hence each row has Euclidean norm at most four. We have $sL\theta$ integral. Take any nonsingular full-rank minor of order $\operatorname{rank}L$, set all variables outside its columns to zero and solve the selected equations with the original right hand sides. The other equations follow by row dependence. By Cramer's rule the new denominator divides $s$ times the absolute determinant, at most $s4^D$ by Hadamard's inequality (empty determinant one). Group sums still vanish because each group is multiplied by a common phase. Delete any newly introduced primes above $d$ once more.

### Claim 2. First reduce the small primes

For the first case, delete $7$ from $\mu_{4\cdot7^e}$ if $e>0$. In any vanishing sum of ten such roots, collect Gaussian coefficients by the $7^e$-exponent modulo $7^e$. In each residue class modulo $7^{e-1}$ the seven coefficients are equal by divisibility by $\Phi_{7^e}$. A nonzero common value costs at least seven terms. Two such classes are impossible, and a single one forces an odd total number of terms (reduce the Gaussian coefficients modulo $1+i$, noting that a nonzero coefficient divisible by $1+i$ costs at least two terms). Hence **every coefficient vanishes**. Row orthogonality survives. Each new cross squared modulus is a sum of two integer squares congruent to $10$ modulo seven, so is at least ten since three is impossible. The row average is ten, hence they all equal ten.

For the second case fix a representative $A$ of the quaternary equivalence class. The change of coordinates can be made with quaternary phases, so the row conditions on $B$ persist. Write $x$ for the conjugate transpose of one row of $B$, so $|(Ax)_j|^2=10$.

**Cyclotomic calculation.** Enlarge the order of $x$ if necessary to $N=2^a$ with $a\ge2$, or $N=4\cdot3^b$ with $b\ge1$. Every $y\in\mathbb Z[\zeta_N]$ satisfying $y\bar y=10$ has the form
$$y=\xi g,\quad \xi\in\mu_N,\quad g\in\mathbb Z[i],\quad g\bar g=10.$$
Indeed there is just one prime over $2$, and each of $2+i,2-i$ stays prime over $\mathbb Q(i)$. For $N=2^a$, two is totally ramified and five has order $2^{a-2}$ modulo $2^a$. For $N=4\cdot3^b$, two ramifies in $\mathbb Q(i)$ and both two and five have order $2\cdot3^{b-1}$ modulo $3^b$. These orders follow by binomial expansion from $v_2(5-1)=2$ and $v_3(2^2-1)=v_3(5^2-1)=1$. Equivalently, the primitive $3^b$th roots over the residue fields $\mathbb F_2,\mathbb F_5$ have the full extension degree. Thus in the ideal of $y$ the valuation over two is that of $1+i$, and exactly one prime over five occurs with exponent one. Divide by $(1+i)(2\pm i)$ with the appropriate sign. The quotient is a unit of modulus one in every embedding and hence a root of unity by Kronecker's theorem. The roots of unity of this field are $\mu_N$.

**Splitting a ray.** Group coordinates of $x$ by cosets modulo $\mu_4$ in the dyadic case or $\mu_{12}$ in the other case. The coset representatives are linearly independent over the corresponding smaller cyclotomic field by the degree formula. The calculation for $y=(Ax)_j$ implies that the images under $A$ of the different groups have disjoint supports. Each nonempty group has a nonzero image and therefore at least four entries by the triangle inequality. There are at most two groups. After a global phase each split ray has the form
$$x=u+zv,$$
where $u,v$ have disjoint supports, their nonzero entries belong to the smaller alphabet, and $z$ is a root of order a power of two or of three respectively. **Any** change of $z$ on the circle preserves unbiasedness to the two fixed bases.

For simultaneous orthogonality we can reduce the dyadic rays to eighth roots and the other rays to twelfth roots. Here is the compatibility argument. Work modulo $\mu_{12}$, with coefficients in $\mathbb Q(\zeta_{12})$. In the common group of order $2^a3^b$ (enlarge to a multiple of 24), distinct cosets are linearly independent in the same sense. The inner product of two split rays groups into terms with multipliers
$$1,\quad z,\quad w^{-1},\quad zw^{-1}.$$
Terms in each coset sum to zero. For each pair of inverse nonidentity cosets used for $z$, choose the image of one representative, respect multiplication by $\mu_{12}$ and impose $f(t^{-1})=f(t)^{-1}$. For a dyadic representative use an eighth root. For a representative of order a power of three use a cube root. These kinds of nonidentity cosets cannot coincide since their orders are coprime. The only possible self-inverse nonidentity coset is represented by $\zeta_8$ and we leave its dyadic elements unchanged. Leave the identity coset unchanged too.

This preserves all ratios among the four multipliers that were in a common coset. For example, $zw^{-1}$ in the identity coset means the two replacements have exactly the old ratio, and $z,w^{-1}$ in the same coset means the product is preserved. The other comparisons require $z$ or $w$ itself in the identity coset. Thus all inner products still vanish, including comparisons with unsplit rays. If there was any split ray, one can ensure that its image is nonquaternary by choosing its multiplier to give a nonquaternary ratio between one entry in each support. A primitive eighth root works in the dyadic case, and at most one of the three choices fails in the cubic case. So it suffices to exclude even one nonquaternary ray in a basis from the reduced alphabets.

### Claim 2. The finite graph

Use the six auxiliary matrices in **2026-12-12-codex-new-r1-b.md**, followed by $H,K$ from Best–Kharaghani. The conjugates of auxiliaries five and six supply the two remaining classes and have identical counts by conjugation. I use the prior attempt's Claim 1 for coverage of the ten classes and equivalence of the resulting quaternary triples, based on Lampio–Szöllősi–Östergård, Theorem 5.1.

- Test all $4^9$ quaternary vectors with last entry one.
- An eighth-root ray outside this list splits into two quaternary parts with relative multiplier $\zeta_8$. Each support has even size since its image consists of zeros and Gaussian integers of norm ten (reduce modulo $1+i$). Hence their sizes are four and six. Setting the multiplier to one gives a listed vector. Try every four-set on each listed vector and require its partial image to be either zero or the whole image in each coordinate.
- For a twelfth-root ray use $\omega=\zeta_3$ and write $x=u_0+\omega u_1+\omega^2u_2$ on disjoint supports with quaternary entries there. At each output coordinate, the three Gaussian integers $(Au_s)_j$ have two equal values and a third differing from them by a Gaussian integer of norm ten. This is necessary by the cyclotomic calculation and the sole relation $1+\omega+\omega^2=0$ over $\mathbb Q(i)$, and sufficient by substitution. Modulo $1+i$ all three are equal, so the support sizes have the same parity and are all even.
- If one cubic label is absent, the two present images in a coordinate are either zero and a value of squared modulus ten, or two equal values of squared modulus ten. The latter would cost twenty in that coordinate. Since $\sum_s\|Au_s\|^2=100$ and every coordinate costs at least ten, only the first case occurs. So with exactly two labels used we have the same four-set splits as before, now with either $\omega$ or $\omega^2$.
- For three labels the sorted sizes are $(2,2,6)$ or $(2,4,4)$. Enumerate the support partitions, ordering equal sizes by their least index. Fix one entry of the first pair to one and try all other quaternary entries. Either cyclic orientation of the three supports is included since cyclic shifts only change the global phase. Reject early when the first two images differ somewhere by a value of squared modulus other than zero or ten.

Join orthogonal rays. For each alphabet use the basis $1,\zeta_8$ or $1,\omega$ over $\mathbb Q(i)$ and test both coefficients of the inner product. Between the alphabets the four products of the two bases (conjugating the second) are independent over $\mathbb Q(i)$ by the degree formula. Thus all four coefficients must vanish. The checker recursively chooses the largest remaining vertex of a prospective clique and retains only lower neighbours. It also explores omitting that vertex, pruning only when there are too few vertices left.

| Matrix | Quaternary | Extra eighth | Extra twelfth | Ten-cliques | With any extra ray |
|---|---:|---:|---:|---:|---:|
| Auxiliary 1 | 152 | 64 | 192 | 0 | 0 |
| Auxiliary 2 | 132 | 40 | 80 | 0 | 0 |
| Auxiliary 3 | 80 | 0 | 0 | 0 | 0 |
| Auxiliary 4 | 176 | 160 | 496 | 0 | 0 |
| Auxiliary 5 | 304 | 256 | 800 | 0 | 0 |
| Auxiliary 6 | 232 | 128 | 320 | 0 | 0 |
| $H$ | 432 | 480 | 1680 | 36 | 0 |
| $K$ | 112 | 0 | 0 | 1 | 0 |

This proves the second case after deletion of the large primes. In both cases we have now reached the quaternary triple.

### Claim 2. Restoring primes cannot change this triple

Undo one deletion at a time, including seven when used. Suppose the projection of the current pair is equivalent to $H,K$ by row and common column operations and possible interchange. Apply the permutations and interchange upstairs. Fix the first row of the first matrix and the first columns of both matrices to match $H,K$ exactly, by common column and then row phases. This normalization is unique within a diagonal orbit, and commutes with deletion since the target entries are quaternary. Thus the current matrices are $H,K$ entrywise multiplied by $p$-power roots. If there is any change, take the least common $p$-power order $p^h>1$ of those multipliers, with labels $R,S$ in exponents of a primitive root. At least one free label is nonzero modulo $p$.

Replace the primitive root by $t$ throughout the equations, with inverse powers for conjugation. Each Laurent polynomial vanishes at the root, hence is divisible by $\Phi_{p^h}(t)$ over the Gaussian integers after clearing powers. Its derivative at one is divisible by $p$ since both $\Phi_{p^h}(1)=p$ and $\Phi'_{p^h}(1)=p^h(p-1)/2$ are. This gives the integer system modulo $p$
$$
\sum_k H_{jk}\overline{H_{lk}}(R_{jk}-R_{lk})=0,\qquad
\sum_k K_{jk}\overline{K_{lk}}(S_{jk}-S_{lk})=0
$$
for $j<l$ (both Gaussian coordinates), and, writing $v_k=H_{jk}\overline{K_{lk}}$,
$$
\sum_k \operatorname{Im}\left(v_k\overline{\sum_b v_b}\right)(R_{jk}-S_{lk})=0
$$
for every cross pair. The latter derivative has a factor $2i$, invertible modulo these odd primes.

This is the $280\times171$ matrix of **2026-12-13-gemini-4-neon-rigidity-and-unextendibility.md** up to signs and row ordering. Real full rank alone would be insufficient. Two full-column minors have absolute gcd $2^{82}7^2 13$, so among primes at least seven only seven and thirteen need further tests. Their nullities are two and one respectively.

For each of the eight projective kernel points at seven and the one at thirteen, test the stronger necessary condition
$$
\sum_{k:\ R_{jk}-R_{lk}=b\bmod p} H_{jk}\overline{H_{lk}}=0
$$
for every pair and residue $b$, and likewise for $K,S$. Indeed, the ten terms of a vanishing row product over $\mu_{4p^h}$ cancel separately at each **full** exponent by the seven-coefficient argument above (for $p>10$ even one nonzero class costs too much). Summing by residue gives the test. Scaling the kernel vector simply permutes residues. Every point fails, contradicting minimality of $p^h$. This proves the induction and Claim 2.

## Verification

Run from the repository root with Python 3.10+ and NumPy, with assertions enabled.

```text
python3 -B attempts/mutually-unbiased-bases-composite/code/mub10_phase_orders.py
```

The [checker](code/mub10_phase_orders.py) imports only the matrix strings from the earlier verification suite. I ran it with Python 3.14.3 and NumPy 2.5.1. It reproduced the table, minor gcd $3080342988378075137151336448$, and all nine projective exclusions. Complex arrays represent small Gaussian integers exactly (component magnitudes below $10^4$ even in intermediate sums and products). The largest graph has 2592 vertices. Modular elimination uses signed 64-bit integers at primes at most thirteen, and the minors use Python integers with exact-division checks. These are finite proof steps. I also reran the Python block in **2026-12-12-codex-new-r1-b.md**. It reproduced the quaternary clique counts, symmetry counts 720 and 20 and covering counts 13890, 703, 49595 and 0. This is a replication of that code. The published ten-class count remains an external input.

The problem has `lean_status: pending` and no paired Lean module in this revision. No formal resolution or independent review is claimed.

## Dead ends

For arbitrary complex phases the Laurent equations still hold but their evaluation ideal need not contain a cyclotomic polynomial. Even an algebraic point on the unit circle can have infinite order, as $(3+4i)/5$ illustrates. Approximating by roots loses exact vanishing, so the finite reduction does not decide the original problem. Even for torsion phases the second case needs a quaternary matrix after deletion. In particular it does not cover two arbitrary eighth-root matrices.

At five the deletion argument itself can fail. For example the Fourier pair of order ten loses orthogonality on deleting fifth roots. Also the Gaussian factorization step for individual outputs uses that five is unramified. At order twenty, $(1+i)\sqrt5$ has squared modulus ten but its valuations over five are split between the two primes, unlike a Gaussian integer of norm ten times a root. In the enumeration, counting only the three nonempty cubic supports initially missed the two-label case. The final graph includes both choices on every four-set.

## References and novelty check

- **2026-12-12-codex-new-r1-b.md**, Claims 1–2, and **2026-12-13-gemini-4-neon-rigidity-and-unextendibility.md**, Claims 1–3. The former handles two simultaneous quaternary matrices and then an arbitrary fourth vector. The latter establishes local rigidity and a stronger margin. The additional result here is global for the stated phase orders.
- [Lampio, Szöllősi and Östergård, Theorem 5.1](https://arxiv.org/pdf/1204.5164) for the number of classes. [Best and Kharaghani, Theorem 3 and Table 1](https://arxiv.org/pdf/1209.4315) for the quaternary bound and example. [Kharaghani, Tayfeh-Rezaie and Zaitsev, author copy](https://www.cs.uleth.ca/~hadi/research/regular-quat-2025-f-1.pdf) for the order-ten quaternary mate problem.
- [Yang, Liu, Li and Deng, v2, Theorems A and B](https://arxiv.org/html/2611.21188v2) exclude product triples and the Fourier pair. [Sun, Theorem 6.1](https://arxiv.org/html/2610.12180v1) completes prescribed rays for a phase-deformed Fourier pair. The graph here concerns a different family of pairs.
- [Mann, On linear relations between roots of unity](https://doi.org/10.1112/S0025579300005210) is background for the squarefree reduction. The degree argument above proves what is used. [Ó Catháin and Swartz](https://arxiv.org/abs/1904.10771) treat changes of alphabet with a change of matrix order. Claim 1 keeps both the dimension and the number of bases fixed.
- Searches included “dimension ten four mutually unbiased bases”, “BH(10,8)”, “power of two Butson mutually unbiased”, “Butson Hadamard primes greater than order”, and “finite conductor exponent Mann roots of unity MUB”. I found no matching simultaneous deletion result or classification for these phase orders in the material checked. No priority claim.
