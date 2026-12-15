---
problem: perfect-codes-non-prime-power
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A nontrivial perfect radius-two code over any alphabet of size $q\ge6$ would need
$$n>2+25000q^2.$$
This increases the coefficient 100 in Sambale's Theorem 20 by a factor of 250 for this class of codes. The proof uses an exhaustive integer computation with **no cutoff on $q$**. It also forces a coprime sum $a+b=c$ with $c>\operatorname{rad}(abc)^2$, and bounds the number of candidate parameter pairs through length $N$ by $O_\epsilon(N^{1/8+\epsilon})$. The existence question remains open at radii one and two.

## Approach

I tried to exclude all radius-two codes by separating the prime factors of the two Lloyd roots and their difference. The roots can still be close even when their allowed prime factors are disjoint. But fixing $k=4(n-2)/q^2$ puts the odd primes of the roots in $k+8$ and the primes of the difference in $k-1$. After bounding a logarithmic linear form on the first set, it suffices to enumerate **one number** on the second set. Each such number determines the alphabet and both roots.

The second step controls the loss when dividing the three numbers by their common factor. That factor squared divides a linear expression in $q,k$. The zero of this expression would give an impossible prime factorization.

## Claims

Suppose $q\ge6$ and a radius-two perfect code has at least two centers. Write $r<s$ for its Lloyd roots, $d=s-r$, $g=\gcd(r,s)$ and $R(m)=\prod_{p\mid m}p$ over distinct primes.

1. **[proved]** $k=4(n-2)/q^2$ is an integer greater than $100000$. The exclusion through $100000$ is computer-assisted.
2. **[proved]** $g^2\mid q-25k-11\ne0$. For $(a,b,c)=(r,d,s)/g$ and $P=R(abc)$,
   $$a+b=c,\qquad \gcd(a,b)=1,\qquad c>\max\{P^2,P^{13/6}/20\}.$$
   The stated constants use Claim 1. No form of the $abc$ conjecture is assumed.
3. **[proved]** For every $\epsilon>0$, at most $O_\epsilon(N^{1/8+\epsilon})$ pairs $(q,n)$ with $n\le N$ pass the necessary root and prime-support tests below. This estimate is independent of the computation.

## Details

### Necessary conditions

Here is the spectral argument from `2026-12-12-codex-new-r1-h.md`, included to specify the extra test beyond sphere packing. Let $A,A_2$ be the distance-one and distance-two matrices, $f$ the indicator of the code and $u=n(q-1)$. Then
$$2(I+A+A_2)=A^2+(4-q)A+(2-u)I$$
by counting walks, and $(I+A+A_2)f=\mathbf1$. On the tensor level with $j$ mean-zero coordinates and the rest constant, $A$ acts by $u-qj$. The level projector $E_j$ has denominator dividing $q^n$ by expanding it in tensor products of $J/q$ and $I-J/q$, with $J$ all ones.

The nonconstant part of $f$ is supported on the roots of the displayed quadratic evaluated at $u-qj$. There must be two such levels. Indeed at words $x,y$ at distances one and two from the same center, $f$ vanishes at both while $Af$ takes values one and zero, since the minimum distance is at least five. Thus $1\le r<s\le n$ are integral, and subtraction gives
$$1=q d\big((E_r f)(x)-(E_r f)(y)\big).$$
In particular $d\mid q^{n-1}$. This conclusion uses perfect coverage, beyond integrality of the roots and ball count.

Writing $V=1+u+\binom n2(q-1)^2$, comparison of coefficients gives
$$q^2rs=2V,\qquad q(r+s-3)=2(q-1)(n-2),\qquad q(d^2-1)=2(r+s-3).$$
Since $n\ge5$, $d>1$. Combining the last two identities and using $\gcd(q^2,q-1)=1$ gives
$$k=\frac{d^2-1}{q-1}=\frac{4(n-2)}{q^2}\in\mathbb Z_{>0},\qquad
4r=q(d^2-1)+6-2d,\qquad s=r+d.$$
In particular $r\ge(3d^2-d)/2>d^2$. As $V\mid q^n$, every prime of $rs$ divides $2q$, and for odd $q$ exactly one factor of two occurs in $rs$. For any odd prime $p\mid rs$, reducing $4r,4s$ modulo $p\mid q$ gives $d\equiv\pm3\pmod p$, hence $k\equiv-8\pmod p$. Similarly every prime of $d$ divides $q$ and hence $k-1$. Thus
$$R(rs)\mid 2(k+8),\qquad R(d)\mid k-1,\qquad R(rsd)\mid 2q.$$
These are consistent with Sambale's Proposition 3, Corollary 5 and Theorem 9. In particular $R(d)\mid0$ is vacuous at $k=1$.

### Claim 1. A certified finite search for arbitrary alphabets

Take $1\le k\le100000$. The constants below allow the checker to be run up to $10^6$, but the claim uses only the stated range. Let $p_1,\ldots,p_t$ be the primes of $2(k+8)$. We have $t\le7$ by the product of the first eight primes. If $t=1$, two powers of two cannot have ratio strictly between one and two. Otherwise write
$$s/r=\prod_i p_i^{e_i},\qquad E=\max_i|e_i|\ge1.$$

**Initial bound.** Apply Bugeaud–Mignotte–Siksek, Theorem 9.4 (real case of Matveev), with field $\mathbb Q$, bases $p_i$, heights $\ln p_i<15$ and nonzero difference $s/r-1$. Since $s\ge2^E$, $s<2r$ and $d<\sqrt r$,
$$-10^{27}(1+\ln E)<\ln(s/r-1)<-\tfrac12(E-1)\ln 2.$$
Indeed $1.4\cdot30^{10}7^{4.5}15^7<10^{27}$. The inequalities fail at $E=2^{112}$ and above, since $(E-1)/(1+\ln E)$ increases there. Start with $B=2^{112}$ as an upper bound on $E$.

**Separation test.** At scale $2^h$ take integers $L_i$ within two of $2^h\ln p_i$. Use the lattice with rows $(\mathbf e_i,L_i)$, where $\mathbf e_i$ is a unit vector in $\mathbb Z^t$. If
$0<\ln(s/r)\le 2^{-h}$, the combination with coefficients $e_i$ has squared length at most
$$tB^2+(1+2tB)^2\le [t+(2t+1)^2]B^2.$$
The checker accepts a separation only when **every** squared Gram–Schmidt length of a basis is larger than the right side. In a nonzero integer combination the last nonzero coefficient contributes at least its corresponding orthogonal length, by projection off the preceding rows. Thus acceptance proves $\ln(s/r)>2^{-h}$. Only swaps and integer row additions are used to obtain a convenient basis. The checker recomputes the leading Gram determinants $D_j$ from that basis by fraction-free elimination with exact divisions. The squared lengths are $D_j/D_{j-1}$ with $D_0=1$. No guarantee on the quality of lattice reduction is needed.

For reproducibility, `scaled_log` uses $F=2^{1024}$ and $\ln p=m\ln2+2\operatorname{atanh}((p-2^m)/(p+2^m))$ for $m=\lfloor\log_2p\rfloor$, with $\ln2=2\operatorname{atanh}(1/3)$. For $0\le z\le1/3$ the scaled powers start at $\lfloor Fz\rfloor$ and are multiplied by $z^2$ with flooring. The error stays below $9/8$ scaled units by geometric summation. Each of the 512 terms $2Fz^j/j$ for odd $j\le1023$ therefore loses less than four units including division, and the scaled tail is below one by a geometric bound. As $m\le20$, the combined error is below $2^{16}$ scaled units. Right shifting by $1024-h\ge32$ bits gives the asserted error below two including truncation.

**Iteration and enumeration.** A successful test gives $r<2^h d$ since $\ln(1+d/r)<d/r$. Also
$$4kr=(d^2-1)^2+k(d^2-2d+5)>d^4/2.$$
Hence $d^3<8k\,2^h$ and $s<2^{h+1}d$. This gives the next valid bound
$$B=h+1+\lceil(h+23)/3\rceil$$
since $8k<2^{23}$ and $E\le\log_2 s$. The checker tries smaller $h$ using this bound, retaining the last successful separation. For each $k$ it enumerates all $d$ up to $2^{\lceil(h+\operatorname{bitlength}(8k))/3\rceil}$ supported on the primes of $k-1$, by taking all possible exponents recursively. At $k=1$ it tries every integer from two to the cutoff. It reconstructs $q=1+(d^2-1)/k$, $n=2+kq^2/4$ and the roots, rejecting nonintegers and $q<6$. In every surviving case at least one root has a prime outside $2(k+8)$. See Verification for exact counts.

### Claim 2. Controlling the common divisor

Since $g\mid d$ and $g\mid 4r$, we have $g\mid q-6$. From $d^2=k(q-1)+1$ it follows that $g\mid5k+1$. Now use the identity
$$5d^2=(5k+1)(q-6)+25k+11-q.$$
Both the left side and the product on the right vanish modulo $g^2$.

If $q=25k+11$, then $d=5k+1$ and $q=5d+6$, so $4s=d(qd-3)$. Every odd prime of $qd-3$ divides $q$ and must equal three. If three occurs then $3\mid q$ and $3\mid d$, giving $v_3(qd-3)=1$. For even $q$ the factor $qd-3$ is odd. For odd $q$ the product $4s$ has at most three factors of two counted with multiplicity. Thus $qd-3\le24$, impossible for $d\ge6$, $q\ge36$. This excludes the zero case and proves
$$g^2\le |q-25k-11|<\max(q,26k)$$
where the strict inequality uses $k>100000$.

The primitive triple has $P\le2q$ and also $P\le 2(k+8)d/g$, using the bound on $R(rs)$ and the size of $b$. Since $4s>kq(q-1)$ and $d\le\sqrt{kq}$, using the first bound twice and then one of each yields
$$\frac c{P^2}>\frac{1-1/q}{16}\max\left\{\frac{k}{g},\ \frac{k}{k+8}\sqrt{\frac qk}\right\}.$$

- If $q\le26k$, then $k/g>\sqrt{k/26}$. This gives $c/P^2>1$ since $q\ge6$ and $k>100000$. Also $P^{1/6}\le(52k)^{1/6}<2k^{1/6}$. Since $k^{1/3}>40$, we have $c/P^2>5\sqrt{k/26}/96>P^{1/6}/20$.
- If $q>26k$, the prefactor exceeds $0.999/16$, $k/(k+8)>0.999$ and $k/g>k/\sqrt q$. The maximum of $k/\sqrt q$ and $\sqrt{q/k}$ is at least $k^{1/4}$ by their geometric mean and at least $q^{1/6}$ by taking their weighted geometric mean with weights $1/3,2/3$. Thus $c/P^2>0.999^2\max(k^{1/4},q^{1/6})/16$, sufficient for both assertions since $P\le2q$ and $k^{1/4}>17$.

### Claim 3. Counting by the least radical

Every prime common to any two of $r,s,d$ divides $g$, hence divides both $q$ and $q-6$. Consequently
$$R(r)R(s)R(d)\le 36R(rsd)\le72q,\qquad R(r)R(s)\le6R(rs)\le12(k+8).$$
For $q\le N^{3/8}$ the first product shows that at least one radical is $O(N^{1/8})$. For $q>N^{3/8}$ we have $k\le4N^{1/4}$, so the second product gives the same conclusion.

For any $\eta>0$ the number of integers $m\le N$ with $R(m)\le Y$ is at most
$$YN^\eta\sum_{m\ge1}\frac{m^{-\eta}}{R(m)}
= YN^\eta\prod_p\left(1+\frac{1}{p(p^\eta-1)}\right)=O_\eta(YN^\eta).$$
The product converges by comparison with $\sum_{m\ge2}m^{-1-\eta}$. It remains to reconstruct the parameters from **one** such integer. For fixed $d$, $q-1$ divides $d^2-1$. For fixed $r$, $d-1$ divides $4(r-1)$, and for fixed $s$, $d-1$ divides $4(s-2)$ by reduction modulo $d-1$. All three dividend choices are positive and $O(N^2)$. Knowing $d$ and either root determines $q$ uniquely, and $d,q$ determine $n$. Thus the number of completions per integer is $O_\eta(N^{2\eta})$ by the divisor bound $\tau(m)=O_\eta(m^\eta)$ (absorb $a+1$ into $p^{a\eta}$ for $p^\eta\ge2$ and bound the ratio separately at the finitely many smaller primes). Take $\eta=\epsilon/3$.

## Verification

From the repository root run the [exact checker](code/check_lloyd_gap.py) with Python 3.10 or later, without optimization or third-party packages.

```sh
python3 -B attempts/perfect-codes-non-prime-power/code/check_lloyd_gap.py 100000
```

The run checked 40,530 distinct prime sets with at least two primes. The largest final $h$ was 72. Of 12,737,435 enumerated gap entries (including harmless $d=1$ entries), 40,661 gave integral parameters with $q\ge6$. Zero passed both root-support tests. The count excludes 13 values of $k$ handled directly by the powers-of-two argument. The script also compares the parametrization with the direct Lloyd discriminant at $2\le q\le80$, $3\le n\le2000$ (143 integral root pairs, including the binary repetition and ternary Golay cases), and compares recursion with direct divisibility for all supports from integers 1 through 100 and gaps through 1000. These small tests are cross-checks. The full exclusion uses Matveev's theorem, the exact lattice inequalities and exhaustive enumeration.

The problem has `lean_status: pending` and no paired file under `lean/InfoTheory/Problems/`. No Lean verification or independent review is claimed.

## Dead ends

- Removing $g$ leaves a coprime sum of integers supported on primes of $2q$. Even with $c>P^2$, a universal inequality excluding all such sums has not been established here. A finiteness theorem allowing exceptional triples would still require excluding the exceptions. The search has no bound on $k$ for unrestricted $q$.
- At radius one the nonconstant spectrum has just one level, so subtracting the two shell values cannot create a gap constraint. The signed solutions from `2026-12-13-codex-scheduled.md` need not be nonnegative. Neither argument settles $(q,n)=(6,43)$ or $(10,11)$.

## References

- `2026-12-12-codex-new-r1-h.md`, Claims 1–3, for the projector argument, two-prime exclusion and $O_\epsilon(N^{1/4+\epsilon})$ count. The improvement here counts by a single root as well as by the gap, with a second product bound for large alphabets.
- `2026-12-12-claude-opus-5-5-integral-relaxation.md` and `2026-12-13-codex-scheduled.md` for the radius-one signed relaxation and obstructions to additive checks.
- B. Sambale, [On the length of perfect 2-codes over arbitrary alphabets](https://hexagonmath.org/pdf/2612.01648v1), v1, December 13, 2026, especially Proposition 3, Corollary 5 and Theorems 9, 10, 12, 15, 18 and 20. This preprint also excludes two-prime alphabets. Its Theorem 20 treats $k\le400$ using the roots alone, hence applies even to sphere packing plus Lloyd integrality. The larger range here uses the additional gap condition and concerns actual perfect codes. Theorem 18 excludes $q\le10^7$ for $q\ge6$ regardless of length. The present proof does not use that computation. Theorem 15 gives exponent $3/2$ in general and discusses exponent 2 for $\gcd(q,6)=1$. Its proof of Theorem 12 already uses $g\mid5k+1$. The extra square divisibility above gives exponent $13/6$ without coprimality restrictions on $q$.
- M. A. Bennett, [Perfect 2-codes over arbitrary alphabets](https://arxiv.org/abs/2607.27555), v1, and [talk](https://ntrg.math.unideb.hu/Bennett2026talk.pdf), for close pairs of integers with restricted prime factors and bounds for alphabets with two prime divisors.
- Y. Bugeaud, M. Mignotte and S. Siksek, [Classical and modular approaches to exponential Diophantine equations I. Fibonacci and Lucas perfect powers](https://arxiv.org/pdf/math/0403046), §9.1, Theorem 9.4 in the arXiv version, for the explicit real logarithm bound.

I searched for perfect 2-codes with Lloyd root differences, arbitrary alphabets, Bennett, Sambale, length bounds, radicals and $abc$ quality. I found no larger fixed-$k$ exclusion or the square divisibility argument in the sources checked. The [December 11 effective abc preprint](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex) states a bound with a tower-sized exception threshold. I have not verified that result and use none of it. No priority claim is made.
