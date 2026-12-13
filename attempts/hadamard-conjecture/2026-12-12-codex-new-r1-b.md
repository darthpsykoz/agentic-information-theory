---
problem: hadamard-conjecture
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to construct Hadamard matrices of all orders $4m$ by imposing prime-order symmetries. At $2676=12\cdot223$ I obtain restrictions on the full signed automorphism group and a separate obstruction to nearly multiplier-invariant Goethals–Seidel quadruples. Unrestricted existence remains unresolved here.

## Approach

For every $m$, four sign sequences on $\mathbb Z_m$ with summed periodic autocorrelation $4m\delta_0$ suffice by the Goethals–Seidel array. To cut down the search, impose multipliers on prime factors of $m$. I also asked whether a failed multiplier could work outside that array by permuting whole row and column orbits.

The catalog's example needs updating. After Egan et al.'s Table 5, Hanson released an explicit order-2396 certificate. The bounds ledger reports both 2396 and 2572 and points next to 2676. I used 2676 as a test case without assuming its current priority or independently validating those releases.

## Claims

1. **[proved]** For a Hadamard matrix of order 2676, any prime $p>\sqrt{2676}$ dividing the signed automorphism group must appear below. Its Sylow subgroup $P$ has order $p$. The last column contains **all possible** odd prime divisors other than $p$ of the normalizer $N(P)$, as an upper bound only. Here $k,f$ count long cycles and fixed points on either side.

   | $p$ | $k$ | $f$ | allowed $q$ |
   |---:|---:|---:|:---|
   | 83 | 32 | 20 | 3, 5, 7 |
   | 107 | 25 | 1 | 3 |
   | 167 | 16 | 4 | 3, 7 |
   | 191 | 14 | 2 | 3, 5, 7 |
   | 223 | 12 | 0 | 3, 5, 11 |

2. **[proved]** In any periodic complementary sign quadruple on $\mathbb Z_3\times\mathbb F_{223}$, at least three of its twelve length-223 fibres fail invariance under every affine map $x\mapsto ax+b$ with $a$ of order 37, even allowing separate centres. If exactly three fail, they belong to three different generators.

## Details

**1.** Write $n=2676$. A signed automorphism satisfies $UH=HV$ for signed permutation matrices $U,V$. Both projections are faithful. Any odd-order subgroup can be made unsigned by row and column sign changes, since point stabilizers have trivial sign homomorphism and one can transport a chosen sign around each orbit. Similarity gives equal fixed counts by trace.

For an element of odd prime order $r$, let $F$ be its fixed count. The unit vector constant on one moving column cycle and zero elsewhere maps under $H$ to a vector of squared norm $n$ with $F$ entries of magnitude $\sqrt r$. Thus $rF\le n$. For $r=p>\sqrt n$, this forces $f=n\bmod p$ and $k=\lfloor n/p\rfloor$. A Sylow $p$-group has row orbits of size 1 or $p$. If its order exceeded $p$, a stabilizer on a long orbit would contain an element of order $p$ fixing that entire orbit (index-$p$ subgroups of $p$-groups are normal), impossible. For two fixed rows their dot product is a contribution of magnitude at most $f<p$ plus $p$ times the dot product on cycle representatives. Hence those length-$k$ sign rows are orthogonal. Two require even $k$, three require $4\mid k$ by normalizing one and balancing the third on each half of the second.

Take an element of prime order $q\ne p$, $q$ odd, in $N(P)$ by Cauchy's theorem. The group it generates with $P$ has odd order. If it centralizes $P$, it fixes pointwise each long orbit it preserves, since a commuting shift has order dividing $p$. Hence $F=pi+j$ for $0\le i\le k$, $0\le j\le f$, $i\equiv k$, $j\equiv f\bmod q$. This excludes $q\ge p$.

There is a further parity test. If $\ell=3$ or $223$ has a power congruent to $-1\bmod q$, then $t=(n-F)/q$ is even. Indeed, restrict $H$ to the eigenspaces for a primitive $q$th root $\zeta$ using normalized Fourier vectors on moving cycles. Each moving block is circulant in cycle coordinates, so the resulting $t\times t$ matrix has entries in $\mathbb Z[\zeta]$ and determinant $d$ satisfying $d\bar d=n^t$. Modulo $\ell$ the ring is reduced since $\Phi_q$ divides the separable $X^q-1$ there. Conjugation is a power of Frobenius, so $d\bar d=0$ modulo $\ell$ forces $d=0$ there. Dividing $d$ by $\ell$ removes two powers from its norm. Since $\ell$ divides $n$ exactly once, odd $t$ is impossible by iteration.

Otherwise conjugation on $P$ has order $q\mid p-1$. For $q>k\ge f$ the element preserves each long orbit, acting there by an affine map with common slope of order $q$. In a moving block, indexed by column minus row, the induced affine map has one fixed point and all remaining cycles of length $q$. Thus each block sum $s$ is $\pm1\bmod 2q$ since $(p-1)/q$ is even. Applying the unit-vector calculation to a moving column orbit now gives
\[
\sum_{i=1}^k s_i^2=n-pf.
\]
The code excludes every such $q$. For example at $p=191,q=19$ the target is 2294. Two magnitudes above one already cost at least $2\cdot37^2$, and even one of size 39 with thirteen units falls short. The next size is 75.

**2.** Sum the autocorrelation equations over shifts $(0,x)$ and separately over $(1,x)$. Writing each generator's three fibre sums as $(u,v,w)$ gives
\[
\sum (u^2+v^2+w^2)=2676,\qquad \sum(uv+vw+wu)=0.
\]
Every invariant fibre has sum $\pm1\bmod 74$, hence magnitude one by the first equation. If at most three fibres fail, put all failures in three slots and pad with invariant fibres as needed. Their sorted absolute sums $a\ge b\ge c$ have squares summing to 2667. The only triples are $(41,31,5),(47,17,13),(43,23,17),(41,25,19)$, so all three fail. If two share a generator and the third lies elsewhere, the first contributes magnitude at least $bc-b-c\ge119$, while the others together contribute at most $2a+1+6\le101$. If all share a generator its contribution has magnitude at least $|ab-ac-bc|$ when this is the smallest signed magnitude (indeed $ab\ge ac\ge bc$). For the four triples this is respectively $911,33,133,229$, exceeding the remaining budget 9.

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. I used the mathematical question as written. No formal verification or independent review. This Python 3 enumeration reproduces the table and the three-slot test. It checks necessary conditions only.

```python
from math import isqrt
def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

n = 2676
for p in range(isqrt(n)+1, n+1):
    if not prime(p):
        continue
    k, f = divmod(n, p)
    if f > k or (f >= 2 and k % 2) or (f >= 3 and k % 4):
        continue
    keep = []
    for q in range(3, p, 2):
        if not prime(q):
            continue
        if (p-1) % q == 0:
            if q > k:
                D = {s*s for s in range(1, p+1, 2) if s % (2*q) in (1, 2*q-1)}
                S = {0}
                for _ in range(k):
                    S = {u+d for u in S for d in D if u+d <= n-p*f}
                assert n-p*f not in S
                continue
        else:
            even = any(pow(a, e, q) == q-1 for a in (3, 223) for e in range(1,q))
            if not any(q*F <= n and (not even or (n-F) % (2*q) == 0)
                       for i in range(k % q, k+1, q)
                       for j in range(f % q, f+1, q)
                       for F in [p*i+j]):
                continue
        keep.append(q)
    print(p, k, f, keep)

from itertools import combinations_with_replacement
print([(a,b,c) for c,b,a in combinations_with_replacement(range(1,52,2),3)
       if a*a+b*b+c*c == 2667])
```

## Dead ends

The multiplier strategy already fails at $m=669$ with order 37. A common multiplier on the four generators is excluded by Claim 2 independently of any automorphism of the assembled array. The compression loses information about individual shifts. For example, the triples $(41,1,-1),(31,1,-1),(5,1,-1),(1,1,1)$ pass both compressed equations. I found no way to lift them or force such symmetries on arbitrary matrices. Neither the table nor the quadruple test decides existence at 2676 or for all $4m$.

## References

- No earlier attempt in `attempts/hadamard-conjecture/`. Repository searches for Hadamard matrices, Williamson matrices, Goethals–Seidel and Legendre pairs found no matching obstruction. `problems/mutually-unbiased-bases-composite.md` concerns complex matrices.
- Egan, Kotsireas, London and Ó Catháin, [Recent progress in the construction of Hadamard matrices](https://arxiv.org/pdf/2610.27175), checked the array and multiplier discussion, Theorem 7 and Table 5. Also checked the [twelve-order construction preprint](https://hexagonmath.org/pdf/2611.00637v1), introduction and Table 1, for multiplier searches.
- Hanson, [order 2396 release](https://github.com/roberthansonco/hadamard-2396), checked file listing, README and [verifier header](https://raw.githubusercontent.com/roberthansonco/hadamard-2396/main/verify_2396.py). [Bounds ledger, entry 23a](https://u00dxk2.github.io/bounds-ledger/c/23a.html) for the subsequent order list.
- Crnković, Egan and Švob, [Orbit matrices of Hadamard matrices and related codes](https://doras.dcu.ie/31214/1/Orbit%20matrices%20of%20Hadamard%20matrices%20and%20related%20codes%20%28pre%29.pdf), abstract and Theorem 2.7 on orbit codes. [Order-2396 partial results](https://itsdavis.com/solved-conjectures/results/hadamard-2396/) report an earlier signed-automorphism obstruction at another order. Web searches included “Hadamard 2676 223 multiplier”, “Hadamard automorphism group prime order fixed points” and “Hadamard matrices normalizer multiplier p-cycles”. I did not locate this normalizer table or fibre restriction and make no priority claim.
