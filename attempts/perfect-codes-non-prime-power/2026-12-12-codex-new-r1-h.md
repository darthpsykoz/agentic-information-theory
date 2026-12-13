---
problem: perfect-codes-non-prime-power
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I exclude nontrivial radius-two perfect codes whenever the alphabet size has exactly two distinct prime divisors, with arbitrary exponents. The key is that the **gap** between the Lloyd roots has prime support in the alphabet size. The existence question remains open, including radius one, where Heden and Roos already excluded the problem file's length-19 example.

## Approach

I tried to construct a radius-one tiling by syndromes, then looked for an obstruction valid for nonlinear codes. The integer denominators of Hamming spectral projections give more information at radius two because two nonconstant levels must interpolate the different neighbor counts on the first two shells.

## Claims

1. **[proved]** For any nontrivial radius-two perfect code, its Lloyd roots $r<s$ satisfy $s-r\mid q^{n-1}$.
2. **[proved]** If $q$ is not a prime power, radius two requires at least three distinct primes dividing $q$.
3. **[proved]** For such alphabets the number of possible radius-two parameter pairs $(q,n)$ with $n\le N$ is $O_\epsilon(N^{1/4+\epsilon})$ for every $\epsilon>0$. Assuming the integer $abc$ conjecture, only finitely many pairs are possible even without the length cutoff.

## Details

**Claim 1.** Let $f=1_C$, let $A,A_2$ be the distance-one and distance-two matrices, and put $k=n(q-1)$. Disjoint balls imply minimum distance at least five, hence $n\ge5$. Counting two-step walks gives
$$2(I+A+A_2)=A^2+(4-q)A+(2-k)I.$$
On each coordinate take the two projections $J/q$ and $I-J/q$ with $J$ all ones. Sum the tensor products using the second projection exactly $j$ times to obtain $E_j$. They decompose the identity, $AE_j=(k-qj)E_j$, and $q^n E_j$ is integral.

Since $(I+A+A_2)f=\mathbf1$, the nonconstant levels of $f$ occur only at roots of
$$L(j)=(k-qj)^2+(4-q)(k-qj)+2-k.$$
Take words $x,y$ at distances one and two from the same codeword. Then $f(x)=f(y)=0$ while $Af(x)=1$ and $Af(y)=0$, by minimum distance. Thus one nonconstant level cannot suffice. There are exactly two distinct integral roots $r<s$ in $[1,n]$. Subtracting the values at $x,y$ cancels both the constant and the $f$ term in $(A-(k-qs)I)f$, giving
$$1=q(s-r)\big((E_r f)(x)-(E_r f)(y)\big).$$
This proves the divisibility without any integrality assumption on the dual distance distribution.

**Claim 2.** Write $d=s-r$, $V=1+k+\binom n2(q-1)^2$. Expanding $L$ gives the Reuvers identities (also Bennett, equations (3)–(5))
$$q^2rs=2V,\qquad q(r+s-3)=2(q-1)(n-2),\qquad q(d^2-1)=2(r+s-3).$$
Consequently
$$q^2(d^2-1)=4(q-1)(n-2),\qquad 4r=q(d^2-1)+6-2d.$$
In particular $q-1\mid d^2-1$, $d>1$, and $d^2\ge q\ge6$. Put $g=\gcd(r,s)$ and $(u,v,w)=(r,s,d)/g$. These are pairwise coprime with $u+w=v$. Since $g\le d$,
$$u\ge r/d\ge(3d-1)/2\ge4.$$
By $V\mid q^n$, the primes of $rs$ divide $2q$, and for odd $q$ exactly one factor of two occurs in $rs$. Hence both $u,v$ have a prime divisor of $q$. By Claim 1 the same holds for $w$ if $w>1$, giving three distinct primes.

It remains to exclude $w=1$. Then $g=d$ and the formula for $4r$ gives $d\mid q-6$. Set $h=(q-6)/d$. We have
$$4u=qd-h-2,\qquad 4v=qd-h+2,\qquad h^2\equiv25\pmod{q-1}.$$
Indeed $hd=q-6$ and $d^2\equiv1$. Since $0\le h^2\le(q-6)^2/q<q-1$, necessarily $0\le h\le5$.

- For $h=0$, $q=6$ and neither $u$ nor $v$ is divisible by three, impossible by coprimality.
- For $h=1,2,3,4$, $q-1$ divides $24,21,16,9$, respectively. Keeping only non-prime-powers $q\ge6$ leaves $(h,q)=(2,22),(4,10)$. The first gives $d=8,u=43$, violating prime support, and the second gives $d=1$.
- For $h=5$, $4v=qd-3$ forces $q,d$ odd. Every odd prime of $v$ divides $q$, hence must be three. If $3\mid q$, then $q=5d+6$ gives $3\mid d$, so $9\mid qd$ and $3$ divides $v$ only once. Thus $v\le6$ including the possible factor two, whereas $d\ge3$ and $q=5d+6\ge21$ give $v>6$.

**Claim 3.** Write $R(m)$ for the product of distinct primes dividing $m$. A common prime of $rs$ and $d$ divides both roots and, by Claim 1 and $4r=q(d^2-1)+6-2d$, divides six. Thus
$$R(rs)R(d)\le 6R(rsd)\le12q.$$
As $q^2\le4(n-2)$ by $d^2\ge q$, either $R(rs)$ or $R(d)$ is at most $\sqrt{24}N^{1/4}$. For any $\eta>0$, the number of $m\le N^2$ with $R(m)\le Y$ is at most
$$YN^{2\eta}\sum_{m\ge1}\frac{m^{-\eta}}{R(m)}
= YN^{2\eta}\prod_p\left(1+\frac1{p(p^\eta-1)}\right),$$
whose product converges. Each $rs$ admits at most $\tau(rs)$ factorizations, each determining $q,n$ by the identities above. Each $d$ admits at most $\tau(d^2-1)$ choices of $q-1$, then $n$ is fixed. Here $\tau(m)\ll_\eta m^\eta$ since $a+1\le p^{a\eta}$ for $p^\eta\ge2$ and the finitely many smaller primes cost bounded factors. Taking $\eta=\epsilon/4$ proves the count.

For the conditional assertion, $R(uvw)\le2q$ while $v\ge s/d>q(d^2-1)/(4d)\ge q^{3/2}/8$. The conjectural bound $v\ll R(uvw)^{5/4}$ for coprime $u+w=v$ bounds $q$, then $v$, then $d$ by the same lower bound, and hence $n$.

## Verification

First attempt. The directory was absent and the problem was open with `lean_status: pending`. There is no frozen Lean statement to check. This is a mathematical argument only. I checked the shell subtraction separately from the root arithmetic and retained the extra factor two for odd alphabets. This Python cross-check of packing and root arithmetic returns only $(q,n,r,s)=(2,5,2,4),(3,11,6,9)$ in its rectangle. It tests no code realizability and is unnecessary for the proofs.

```python
from math import isqrt
for q in range(2, 61):
    for n in range(5, 2001):
        V = 1+n*(q-1)+n*(n-1)*(q-1)**2//2
        if pow(q, n, V):
            continue
        z = 2*(q-1)*(n-2)+3*q
        D = z*z-8*V
        t = isqrt(D)
        if t*t != D or (z-t)%(2*q) or (z+t)%(2*q):
            continue
        r, s = (z-t)//(2*q), (z+t)//(2*q)
        assert q*q*((s-r)**2-1) == 4*(q-1)*(n-2)
        print(q, n, r, s)
```

## Dead ends

For an additive radius-one construction the coordinate subgroups in the syndrome quotient would partition the nonzero syndromes after removing zero. Take elements of distinct prime orders from different coordinates. Their sum belongs to one coordinate subgroup, which by taking multiples must contain both elements, impossible. Lenstra proves a stronger group result. For unrestricted codes the single nonconstant level gives no pair of roots to separate. At $q=6,n=19$, Heden–Roos requires $96\mid6^4$, false. At $n=43$ the volume $216=6^3$ divides $6^8$ and the Lloyd root is $36$, so this test stalls. At radius two, three or more primes can support the three coprime terms separately. Neither the counting bound nor conditional finiteness proves nonexistence there.

## References

No prior attempt filenames. Repository searches for Lloyd polynomials, Heden–Roos and Bennett's identifier found no related proof. Web searches included “perfect 2-codes” with “prime divisors”, “Lloyd” with “differences”, “abc conjecture” with “perfect codes”, and the length-19 case. I did not find the three-prime requirement or counting argument in the sources checked. I make no priority claim.

- H. W. Lenstra Jr., [Two theorems on perfect codes](https://hdl.handle.net/1887/3790) (1972), introductory statement of the subgroup theorem.
- O. Heden and C. Roos, [The non-existence of some perfect codes over non-prime power alphabets](https://doi.org/10.1016/j.disc.2011.03.024) (2011), Theorem 1, example and spectral proof.
- H. F. H. Reuvers, [Some non-existence theorems for perfect codes over arbitrary alphabets](https://pure.tue.nl/ws/portalfiles/portal/2326087/140570.pdf) (1977), scanned text around Lemma 3.2.7 and Theorem 3.4.3, which excludes certain odd two-prime alphabets by congruence.
- M. A. Bennett, [Perfect 2-codes over arbitrary alphabets](https://arxiv.org/pdf/2607.27555) (2026, v1), introduction, §§2–3 through the lower-bound argument for the exponent. Theorem 2 leaves finitely many possibilities for $2^\alpha p^\beta$. Claim 2 excludes all of them and also covers arbitrary pairs of odd primes. Claim 3's conditional finiteness drops the prime restrictions of Theorem 5 at the cost of assuming $abc$.
