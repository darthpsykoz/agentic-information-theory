---
problem: higher-order-mds-field-size
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For arbitrary dimension-three MDS(3) codes I get an additive $\Omega(\sqrt n)$ improvement over the secant count $q\ge 1+\binom{n-2}{2}$ of Feneux–Neri–Santonastaso (FNS), Proposition 2.3. The proof gives polynomial interpolation on the columns and a linear improvement for columns on a fixed-degree curve. The quadratic versus cubic exponent gap remains.

## Approach

Fix two columns $A,B$. Parametrize the intersections of their line with all disjoint secants by nonzero field elements. The missing elements control the coefficients of a reciprocal product of linear forms. Varying $A$ gives a matrix of evaluations at all $B$, whose rank can be computed even when the first useful diagonal coefficient vanishes.

## Claims

1. **[proved]** Let $n\ge7$, $d=n-3$, $q=p^h$ and $t=q-1-\binom{n-2}{2}$. For any $[n,3]_q$ MDS(3) code, $t\ge0$. Put $J=t+1$ for odd $q$ and $J=2(t+1)$ for even $q$. If $t<d$, homogeneous forms of degree $J$ in three variables interpolate arbitrary values on fixed nonzero representatives of the columns.
2. **[proved]** In all cases $n\le\binom{J+2}{2}$. Thus
   \[
   q\ge 1+\binom{n-2}{2}+\frac{\sqrt{8n+1}-3}{2c}-1,
   \qquad c=1\text{ for odd }q,\quad c=2\text{ otherwise}.
   \]
   If $m$ columns lie on a nonzero homogeneous equation of degree $e\ge1$, then $m\le e(J+1)$.

## Details

**Proof of Claim 1.** The columns form an arc $K$ in $\mathrm{PG}(2,q)$ with no three secants concurrent outside $K$ (FNS, Lemma 2.2). Directly, repeating a triple of indices as all three subsets forces independence. Three disjoint pairs generically span planes with zero common intersection, as witnessed by the three coordinate planes. Hence their secants cannot concur.

Fix representatives and an ordering. Write $[XCD]=\det(X,C,D)$. For $A\ne B$ the values
\[
v_{CD}=[BCD]/[ACD],\qquad C<D,\quad C,D\notin\{A,B\},
\]
are nonzero and distinct since $B-v_{CD}A$ lies on $CD$ and represents a point of $AB$ outside $K$. Thus the complement $T_{AB}$ in $\mathbb F_q^*$ has size $t\ge0$.

Assume $t<d$. Define degree-$j$ forms by the formal series
\[
\sum_{j\ge0} H_{A,j}(X)u^j=
\prod_{C<D,\ C,D\ne A}\left(1-u\frac{[XCD]}{[ACD]}\right)^{-1}.
\]
At $B\ne A$ the factors involving $B$ are $1$. The series becomes
$\prod_{z\in T_{AB}}(1-zu)/(1-u^{q-1})$. Hence for $t<j<q-1$ the evaluation matrix is diagonal. At $A$ the series is $(1-u)^{-M}$ with $M=\binom{n-1}{2}=q+d-t$. Since $(1-u)^q=1-u^q$, its degree-$j$ coefficient for $j<q$ is $\binom{d-t+j-1}{j}$ in the field. All degrees used below are at most $2d<q-1$ for $d\ge4$.

If $\binom d{t+1}\ne0$ in the field, degree $t+1$ therefore suffices. Surjectivity persists in every higher degree by multiplying each point separator by a linear form nonzero there and rescaling.

If $\binom{d-1}t=0$ in the field, use degree $t$. The diagonal is zero. Write $a$ for the position of $A$ in the ordering and put $D_A=(-1)^a\prod_{C<D,\ C,D\ne A}[ACD]$. Off the diagonal,
\[
H_{A,t}(B)=(-1)^t\prod_{z\in T_{AB}}z
=(-1)^{t+n}D_A/D_B.
\]
Indeed, for $A,B$ in positions $a,b$, the factors involving both points in the ratio of determinant products contribute $-1$ for each third point outside the interval between them and $+1$ inside. Including the prefactors gives sign $(-1)^{a-b+n-2-(|a-b|-1)}=(-1)^{n-1}$. The remaining product is $\prod v_{CD}^{-1}$, and the product of all nonzero field elements is $-1$. Row and column scaling thus gives the all-ones matrix minus the identity. Its kernel is contained in the constant vectors, so every proper subset of columns is independent. For each target point omit one other point, interpolate on the remainder, then multiply by a linear form vanishing at the omitted point and nonzero at the target. This gives degree $t+1$ separators.

It remains that $p\mid\binom d{t+1}$ but $p\nmid\binom{d-1}t$. The identity $(t+1)\binom d{t+1}=d\binom{d-1}t$ gives $v_p(d)>v_p(t+1)$. Since $2q=d(d+1)+2(t+1)$ and $q>d$, this forces $p=2$ and $v_2(d)=v_2(t+1)+1$. Write $b=2^{v_2(t+1)}$, $d=2bD$, $t+1=2bT+b$, with $D$ odd. Oddness of $\binom{d-1}t$ means every set bit of $T$ occurs in $D-1$ by shifting off the low $\log_2(2b)$ bits. This bit criterion follows by expanding $(1+x)^a$ modulo two as the product of $1+x^{2^i}$ over the set bits of $a$. In particular $T$ is even and every set bit of $T+1$ occurs in $D$. Now $j=t+1+b=2b(T+1)$ gives diagonal coefficient $\binom{d+b}j$ odd, with $t<j\le2(t+1)$. This finishes the interpolation proof.

**Proof of Claim 2.** The space of forms has dimension $\binom{J+2}{2}$. On a degree-$e$ equation subtract the dimension of its multiples, $\binom{J-e+2}{2}$ if $J\ge e$ and zero otherwise. The difference is at most $e(J+1)$. For $t\ge d$, $J\ge n-2$, so the dimension bound is automatic and the curve bound follows from $m\le n$ for $e\ge2$ and the arc condition for $e=1$. Solving the dimension inequality gives the displayed bound.

## Verification

First attempt. The directory was absent and `problems/higher-order-mds-field-size.md` was open with `lean_status: pending`. There is no frozen Lean statement. I checked the necessary incidence conditions against the written intersection definition only. I rechecked the empty complement ($t=0$), the potentially singular all-ones-minus-identity matrix, and the degree cutoff before the series wraps around. For example $n=8,q=17$ gives $t=1,J=2$, impossible since $8>6$. No numerical search or independent verification is claimed.

## Dead ends

I tried to force a superquadratic lower bound by using all secant intersections simultaneously. The off-diagonal vanishing begins only above the number of missing elements. Already at $t$ of order $\sqrt n$ the available dimension can accommodate all $n$ evaluations, and for $q$ near $n^2$ the degree is of order $n^2$. This rank argument cannot exclude quadratic fields. The conic-specific weak Sidon argument in FNS uses a common product parametrization of chords, which the determinant ratios for arbitrary columns do not supply.

## References

- No prior attempt filenames. Repository searches for higher-order MDS, MDS(3), projective Sidon sets and concurrent secants found no related attempt. Web searches included “MDS(3) dimension three lower bound field size”, “general position on level two”, “gen2(q)”, and finite-plane semiarcs and Rédei polynomials. I did not find this interpolation bound in the sources checked. No priority claim.
- Brakensiek, Dhar and Gopi, [Improved Field Size Bounds for Higher Order MDS Codes](https://arxiv.org/pdf/2212.11262), Table 2, Question 1.18 and Corollary 2.2.
- Nagy and Weiner, [Extremal secant size distributions in projective planes](https://arxiv.org/pdf/2610.28541), §6, especially Theorem 6.3 and Problem 6.4.
- Pavese and Riet, [Higher order MDS codes from normal rational curves](https://arxiv.org/pdf/2611.41680), Theorems 2.1–2.3 and conclusion on cubic extensions.
- Feneux, Neri and Santonastaso, [Explicit higher order MDS codes of dimension three in every characteristic](https://arxiv.org/pdf/2612.07795), Lemma 2.2, Proposition 2.3 and §4. Their $n^2-7n+11$ bound for conic codes remains stronger in that subclass.
