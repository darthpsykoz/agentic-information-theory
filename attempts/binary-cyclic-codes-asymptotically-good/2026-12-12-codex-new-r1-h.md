---
problem: binary-cyclic-codes-asymptotically-good
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Any good family would yield a good binary cyclic family at odd lengths $B$ with
$\operatorname{ord}_B(2)=\operatorname{ord}_{\operatorname{rad}B}(2)$.
A separate product bound excludes some squarefree lengths even when every pair of prime factors has orders sharing a growing divisor. The general existence question remains open.

## Approach

I tried to force a sparse word inside every positive-density Fourier support. Two kinds of subsets give such words: complete fibers of reduction modulo a divisor, and Cartesian products inside a doubling orbit. The first gives a reduction of length, the second a bound using a different field for each factor.

## Claims

1. **[proved]** Write $N=Hm$ with $H$ a power of two and $m$ odd. Put
   $L=\operatorname{ord}_{\operatorname{rad}m}(2)$, $B=\gcd(m,2^L-1)$ and $T=m/B$, taking order modulo one to be one. For a nonzero binary cyclic code of rate $R$ and relative distance $\delta$,
   $$
   RT\le\sum_{t\mid T,\ t\le1/\delta}\varphi(t).
   $$
   There is a binary cyclic code of length $B$, relative distance at least $\delta$ and rate at least $RT/\sum_{t\mid T,\ t\le1/\delta}t$. Thus restricting the question to the odd lengths in the Summary is equivalent.
2. **[proved]** For any pairwise coprime factorization $B=\prod_i b_i$ with $b_i>1$, put
   $e_i=\operatorname{ord}_{b_i}(2)$,
   $g_i=\gcd(e_i,\operatorname{ord}_{B/b_i}(2))$ and $q_i=2^{g_i}$. Then
   $$
   R\delta\le\frac{\tau(T)}{T}
   \prod_i\left(1-\frac{1-\gcd(b_i,q_i-1)/b_i}{q_i+1}\right),
   $$
   where $\tau$ counts divisors. In particular a good family requires
   $\sum_{i:e_i>g_i}2^{-g_i}=O(1)$ uniformly over factorizations.
3. **[proved]** For each $g=2^h$, $h\ge1$, there are squarefree odd lengths with $s=g2^g$ prime factors whose orders have pairwise gcd exactly $g$, yet every binary cyclic code there satisfies $R\delta\le e^{-g/3}$.

## Details

**1.** Use group coordinates $C_H\times C_m$ by CRT. The algebra on $C_m$ splits into fields indexed by doubling orbits of frequencies, of degrees equal to orbit sizes (factor $x^m-1$ by Frobenius). Over each field $K$ the remaining algebra is $K[y]/((y-1)^H)$. Each nonzero ideal contains $(y-1)^{H-1}=\sum_{j=0}^{H-1}y^j$ and has dimension at most $H$ over $K$. Thus the code contains the $H$-fold repetitions of the odd-length code using all active orbits. Its length-$m$ rate is at least $R$ and its relative distance at least $\delta$.

Write $S$ for this odd code's spectrum. Over a splitting field the code is the span of the characters $j\mapsto\zeta^{aj}$ for $a\in S$ and a primitive $m$th root $\zeta$, with $|S|$ its binary dimension. Any doubling-stable subset defines a binary cyclic subcode by the same factorization. Scalar extension preserves distance since expanding any nonzero word in a basis gives a nonzero base-field word supported inside it.

The powers of $2^L$ modulo $m$ fill the subgroup of units congruent to one modulo $B$. Indeed $\operatorname{rad}m\mid B$, so this subgroup has size $T$. For each $p\mid m$,
$v_p(2^{Lu}-1)=v_p(2^L-1)+v_p(u)$ for $u>0$ by odd-prime lifting of the exponent (raising to $p$ increases the valuation by one by binomial expansion, and powers prime to $p$ preserve it). Thus the order is $T$.

Partition $S$ by $a$ with $\gcd(a,T)=T/t=c$. Write $a=cu$ with $u$ modulo $Bt$ and $\gcd(u,t)=1$. Multiplication by $1+Bj$ sweeps out all lifts of $u\bmod B$ modulo $Bt$, since $u$ is a unit modulo $t$. Hence this stratum consists of $t$ lifts per element of a doubling-stable set $A_t$ modulo $B$. We have
$$
Rm\le |S|=\sum_{t\mid T}t|A_t|,\qquad |A_t|\le B\varphi(t)/t
$$
because every prime of $t$ divides $B$.

Let $D_t$ have spectrum $A_t$ at length $B$ with root $\zeta^T$. At length $Bt$ the lifted characters use root $\zeta^c$. Summing all $t$ lifts of one frequency gives zero off multiples of $t$, and on $j=tv$ gives the original character at $v$ since $t$ is odd. Repeating this word $c$ times gives the corresponding word at length $m$. By linearity and distance invariance, whenever $A_t$ is nonempty,
$\delta\le c\,d(D_t)/m=\delta(D_t)/t$.
This proves the cutoff, the totient bound, and the claimed rate by taking the largest $|A_t|$.

For a good family $T$ is therefore bounded. Also $R\delta\le2/H$ (Babai–Shpilka–Štefankovič, Theorem 1.11). Indeed some field component has ideal dimension at least $RH$ over its field. For the largest power of two $w\le RH$ (use $w=1$ if $RH<1$), it contains $(y-1)^{H-w}=\sum_{j=0}^{H/w-1}y^{wj}$. Setting other components to zero gives a nonzero word on at most $H/w$ blocks of length $m$, so $\delta\le1/w$. Hence $H$ is bounded too and $B\to\infty$. Its radical equals that of $m$ and $B\mid 2^L-1$, giving the asserted order equality. The reverse implication is inclusion.

**2.** Denote the product in Claim 2 by $P$. We first show $R'\delta'\le P$ for every nonzero binary cyclic code of length $B$. In CRT frequency coordinates, take any spectral point $a=(a_i)$. Its doubling orbit contains the whole box
$$
\prod_i\{2^{g_i j}a_i\bmod b_i:j\ge0\}.
$$
Indeed the simultaneous exponent must satisfy $x\equiv g_i j_i\bmod e_i$. These congruences are compatible since $\gcd(e_i,e_k)$ divides both $g_i$ and $g_k$ for distinct indices. This uses only inclusion of the box.

Each side is a Frobenius orbit over $\mathbb F_{q_i}$, defining a code of dimension its size $r_i$. For $r_i\ge2$ its relative distance is at most
$(1-1/q_i)/(1-q_i^{-r_i})\le q_i/(q_i+1)$ by averaging weights over nonzero words. For $r_i=1$ use one. Over a common splitting field the tensor of these words belongs to the original extended code by the character box, and relative weights multiply. Thus $\delta'$ is at most the product of these bounds for **each** spectral point.

Sum over spectral points, enlarge the sum on the right to all frequencies, and divide by $B$. Uniform CRT coordinates are independent and $r_i=1$ exactly when $(q_i-1)a_i=0\bmod b_i$, giving $R'\delta'\le P$. Apply this to each nonempty $D_t$ in Claim 1 and sum
$t|A_t|\delta/B\le P$ to conclude. For $e_i>g_i$ the gcd in the product is a proper divisor, at most $b_i/3$. Now use $1-x\le e^{-x}$ and $\tau(T)\le T$.

**3.** Choose distinct primes $\ell_i>2^g$ and put $z=2^{g/2}$. Take $p_i$ any prime divisor of $(z^{\ell_i}+1)/(z+1)$. It cannot divide $z+1$ since the quotient there is $\ell_i$ modulo $z+1$, and $\ell_i>z+1$. Consequently $\operatorname{ord}_{p_i}(2)$ divides $g\ell_i$ but not $g\ell_i/2$, and cannot equal $g$ (that would give $z=-1\bmod p_i$). Thus it is $g\ell_i$, making the primes distinct. At $N=\prod_i p_i$ we have $B=N$, all $g_i=g$, and Claim 2 gives $R\delta\le\exp(-2s/(3(2^g+1)))\le e^{-g/3}$. Even regrouping into two or more blocks leaves every pair of block orders divisible by $g$.

## Verification

First attempt. The directory was absent and the problem was open. The file has `lean_status: pending` and I found no paired Lean statement, so verification was against the written question only. I rechecked the descent at $t=1$ (pure repetition), $B=1$ (empty product), and shared primes of $B,T$ (no CRT between them). A fixed non-Wieferich odd prime power $m=p^a$ gives $B=p$, whereas a varying prime gives $B=m$. The background's prime-power shorthand should not be used to exclude varying prime lengths. No numerical evidence or formal verification is claimed.

## Dead ends

At prime length with 2 primitive, any spectrum containing a nonzero frequency contains the even-weight code, so $d\le2$ there. Artin's conjecture would supply more such lengths but would leave other primes untouched. At prime length and small order the box has just one side. Weight averaging then gives no vanishing bound, and I could not prove the uniform lower bound on weight plus Fourier support needed for the uncertainty approach. At composite lengths a full Cartesian product of local doubling orbits can fail when orders overlap, which is why Claim 2 pays for the $g_i$.

## References

- No prior attempt filenames for this problem. The related `attempts/normality-binary-linear-codes/2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md` studies covering and normality.
- Martínez-Pérez and Willems, [Is the Class of Cyclic Codes Asymptotically Good?](https://www.researchgate.net/publication/3085711_Is_the_class_of_cyclic_codes_asymptotically_good), author-uploaded IEEE text, §§II–IV (some formulas missing in extraction). Claim 2 varies the field by factor and averages over frequencies, extending the bounded common splitting-degree argument of II.1 to Claim 3.
- Babai, Shpilka and Štefankovič, [Locally Testable Cyclic Codes](https://www.cs.rochester.edu/u/stefanko/Publications/IEEE%20-%20coding.pdf), Theorems 1.9–1.11 and 5.1 and its proof strategy. Claim 1 keeps all strata and extracts a binary code at a single shorter length. Xiong and Zhang, [On Cyclic Codes of Composite Length and the Minimum Distance II](https://researchportal.hkust.edu.hk/en/publications/on-cyclic-codes-of-composite-length-and-the-minimum-distance-ii/), abstract only, describes a bound assuming a primitive nonzero. The stratum argument requires none.
- Evra, Kowalski and Lubotzky, [Good cyclic codes and the uncertainty principle](https://arxiv.org/abs/1703.01080), abstract. Heng and Hu, [Binary Cyclic Codes With Simultaneously Large Minimum Distances and Dual Distances](https://arxiv.org/abs/2607.22137), 2026 abstract, reports distance-product lower bounds that do not establish linear distance.
- Web searches included “asymptotically good cyclic codes” with 2026, uncertainty principle, prime-power reduction, and “cyclic codes” with Wieferich, square-free, and composite minimum distance. I did not locate these precise inequalities in the material checked. No priority claim.
