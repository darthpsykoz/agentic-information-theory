---
problem: hard-square-entropy-constant
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The hard-square entropy constant lies in a gap between consecutive Pisot numbers. I also give a subexponential algorithm, in the maximum quotient size, to compute any prescribed number of $p$-adic digits of square torus counts. Exact counts give maximal algebraic degree for the normalized counts at all powers of every prime through 149 and quadratic degree lower bounds on two mixed-period families. Algebraicity of the limit remains open.

## Approach

Let $A(n)=i(C_n\square C_n)$, where $i$ counts independent sets, $C_2=K_2$, and $C_1$ is a single vertex with a loop (so $A(1)=1$). Write $\gamma_n=A(n)^{1/n^2}$, $r_n=[\mathbb Q(\gamma_n):\mathbb Q]$, and $\kappa=\kappa_2$ for the free-grid limit in the problem. Periodic and free-grid counts give the same normalized limit since deleting the final row and column of a free configuration changes it to a periodic one with at most $2^{2n}$ preimages.

The preceding attempt uses very small $r_n$ to obtain a sufficient condition for transcendence. Since $n^2/r_n$ is the largest exponent of a perfect power of $A(n)$ dividing $n^2$, the direct test is to look for prime factors of that exponent. Translation orbits give access to those divisibility questions without constructing the full torus. I also tested algebraic forms of the limiting value directly against rigorous bounds.

## Claims

1. **[proved]** The constant $\kappa$ is neither a Pisot number of any degree nor a rational number with reduced denominator below $2\,629\,272\,851$.
2. **[proved]** Let $p$ be prime and $m,b\ge1$. For every $k\ge b-1$, the residue $A(mp^k)\bmod p^b$ is given by the same finite sum over sublattices $L\subseteq\mathbb Z^2$ of index at most $p^{b-1}$ and of $p$-power index. The summands are computed by inversion from independent-set counts on $\mathbb Z^2/mL$. If $N=m^2p^{b-1}$, the computation takes at most $\operatorname{poly}(N,b,\log p)2^{O(\sqrt N)}$ bit operations. A direct call to the full torus count would have $m^2p^{2(b-1)}$ vertices at the stabilized index.
3. **[proved]** For every prime $p\le149$ and every $k\ge1$, $r_{p^k}=p^{2k}$. Also $2^{2k}\mid r_{3\cdot 2^k}$ and $5^{2k}\mid r_{2\cdot 5^k}$ for every $k\ge1$. These instances use Claim 2 and the exact integer checks below. In the mixed family $A(2\cdot3^k)$, the residue is $1\bmod81$ for all $k\ge3$.

## Details

### 1. Excluding two algebraic forms of the limit

The independently derived lower and upper transfer-matrix bounds collected in Chan's published FPSAC 2015 Tables 1–2 imply the outward-rounded enclosure
$$
L_0=1.5030480824753322643 \ \le\ \kappa\ \le\
1.5030480824753322646=U_0 .
$$
The tables give a lower endpoint above $L_0$ and an upper endpoint below $U_0$. The enclosure comes from the corner-transfer-matrix bounds.

Dufresnoy and Pisot's theorem on pp. 91–92 puts consecutive Pisot numbers at the positive roots in $(1,\varphi)$ of
$$
P_5(x)=x^6-x^5-x^4+x^2-1,\qquad
P_6(x)=x^5-x^3-x^2-x-1
$$
in increasing order. These are the fifth and sixth smallest Pisot numbers. Each has exactly one root in $(1,\varphi)$. For example, substituting $x=1+y$ in each gives ascending coefficients with exactly one sign change, so Descartes' rule gives uniqueness on $x>1$. The rational sign checks $P_5(1.503)>0$ and $P_6(1.51)<0$ place the entire enclosure strictly in this gap. In particular, any algebraic-integer representation of $\kappa$ must have a conjugate of modulus at least one.

For rationals, the fractions $a/b_0=1842183127/1225631534$ and $c/d=2109740390/1403641317$ strictly bracket $[L_0,U_0]$ and satisfy $b_0 c-ad=1$. If $s/t$ lies strictly between them, then
$$
t=d(b_0s-at)+b_0(ct-ds)\ \ge\ b_0+d=2629272851.
$$
Their mediant lies inside $[L_0,U_0]$, so this denominator bound is sharp given this enclosure alone.

### 2. Orbit inversion and its cost

Fix $m,p,k$ as in Claim 2 and let $H=m\mathbb Z^2/(mp^k\mathbb Z^2)$ act by translations on the independent sets of the side-$mp^k$ torus. The stabilizer of a configuration is $mL/(mp^k\mathbb Z^2)$ for a lattice $L$ containing $p^k\mathbb Z^2$. Its orbit size is $[\mathbb Z^2:L]$. Orbits of size at least $p^b$ contribute multiples of $p^b$. A lattice of index $p^j$ contains $p^j\mathbb Z^2$ since each class in the quotient has order dividing $p^j$. Thus for every surviving orbit size and every $k\ge b-1$, all lattices of that index are available.

For each lattice of index $p^j$ with $0\le j<b$, let $F(L)$ count independent sets on the quotient $\mathbb Z^2/mL$ with its nearest-neighbor generators. When a generator is zero this graph has a loop at every vertex and $F(L)=1$. Pulling back gives a bijection from independent sets on the quotient to torus configurations fixed by $mL/(mp^k\mathbb Z^2)$. If $E(L)$ counts configurations with that exact stabilizer, then
$$
E(L)=F(L)-\sum_{K\supsetneq L} E(K),\qquad
A(mp^k)\equiv \sum_{j=0}^{b-1}\sum_{[\mathbb Z^2:L]=p^j}E(L)\pmod{p^b}.
$$
Strict superlattices have smaller index, so the inversion uses only the same list, traversed by increasing index. Each lattice has unique generators $(a,0),(s,c)$ with $ac=p^j$ and $0\le s<a$. The number of lattices at level $j$ is $\sum_{i=0}^j p^i$, which is polynomial in $N$. In the case $m=1,b=2$, this recovers Svoray's orbit formula in terms of the $p-1$ circulants with steps $(1,s)$, $s\ne0$. The two additional directions kill a generator and contribute only the empty independent set to their fixed sets.

Here is the uniform bound for the quotient computation. In a lattice $\Lambda=mL$ of index $M\le N$, a square of integer points of side $\lfloor\sqrt M\rfloor+1$ has two members in the same coset. Their difference gives a nonzero vector $v\in\Lambda$ of $\ell^\infty$ norm at most $\sqrt M$. Take a shortest such vector. Write $v=g v_0$ where $v_0$ is primitive in $\mathbb Z^2$, and extend $v_0$ to an integer basis of determinant one. In those coordinates the horizontal lattice period is exactly $g$ by minimality, and the other lattice generator is $(s,h)$ with $0\le s<g$ and $gh=M$. There are $h$ cyclic rows of $g$ vertices in the quotient, with a shear at the join. The two nearest-neighbor directions change rows by the signed coordinates of $v_0$. These jumps have magnitude at most $w=\lVert v_0\rVert_\infty$.

Process vertices in row order by the exact include-or-exclude recursion. If $S$ is the set still available, pivot at its first vertex $u$, and add the counts for $S\setminus\{u\}$ and $S\setminus(\{u\}\cup N(u))$. Memoize by $S$. For a fixed first available vertex, all earlier vertices are absent. Any later vertex removed by an earlier selection is in the pivot row, within the next $w$ rows, or in the final $w$ rows through wraparound. Thus there are at most $M2^{g(2w+1)}$ different nonempty states. If $h\le2w+1$ the same bound follows just by counting all masks. Since $gw=\lVert v\rVert_\infty\le\sqrt M$, this is $2^{O(\sqrt M)}$ times a polynomial. The integers counted have $O(M)$ bits, and the lattice search and inversion are polynomial in $N$. This proves the stated bit complexity.

The formula also allows a finite check of successive digits of the $p$-adic limit along any fixed $m$. For $m=1,b=2$, the required quotients have $p$ vertices. Svoray's stabilization congruence alone would require the side-$p$ count on $p^2$ vertices as input, although his separate orbit formula already reduces that particular digit.

### 3. Consequences for perfect powers

For completeness, $\gamma_n$ is an algebraic integer whose conjugates all have modulus $\gamma_n$. Its absolute norm $\gamma_n^{r_n}$ is a positive integer. The least positive exponent making $\gamma_n$ rational is $r_n$, since any smaller one gives a polynomial of smaller degree. Dividing $n^2$ by $r_n$ with remainder then gives $r_n\mid n^2$. If $A(n)$ is a $j$th power with $j\mid n^2$, then $\gamma_n^{n^2/j}$ is integral, so the same division gives $r_n\mid n^2/j$. Conversely $A(n)=(\gamma_n^{r_n})^{n^2/r_n}$. Thus if $p^e\mid n^2$ and $A(n)$ is not a perfect $p$th power, $p^e$ divides $r_n$.

For odd primes through 149, the checker finds $A(p)\equiv1+p t_p\bmod p^2$ with $1\le t_p\le p-1$. At $p=2$ it finds $A(2)\equiv3\bmod4$. Claim 2 with $m=1,b=2$ propagates each residue to every power of that prime. An integer congruent to 1 modulo an odd $p$ is a $p$th power of a $p$-adic integer only if it is 1 modulo $p^2$, by reducing the root modulo $p$ and using the binomial theorem. Also no square is 3 modulo 4. The degrees therefore reach the maximum $n^2$ at these $n$.

For mixed periods the checker finds $A(6)\equiv2\bmod4$ and $A(10)\equiv17\bmod25$. These stabilize along $3\cdot2^k$ and $2\cdot5^k$, respectively. The first gives valuation 1 at 2. In the second, $17^4\equiv21\bmod25$. A unit fifth power has fourth power 1 modulo 25, since Fermat's theorem gives $z^4\equiv1\bmod5$ and hence $z^{20}\equiv1\bmod25$. The two prime parts stated in Claim 3 follow.

## Verification

The finite claims below are proved by exact integer or rational arithmetic. The program implements the lattice inversion and the bounded-width ordering above. It checks the quotient results against a separate transfer-matrix trace for tori of sides $2$ through $7$. The bound for $\kappa$ and the ordering of the Pisot numbers are inputs from the cited publications. Run the Python 3.10+ block directly, or extract it with the following shell command from the repository root.

```sh
awk '/^```python$/{inside=1;next} /^```$/{inside=0} inside' attempts/hard-square-entropy-constant/2026-12-13-codex-scheduled.md | python3
```

```python
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt


def contains(lattice, x, y):
    a, s, c = lattice
    return y % c == 0 and (x - (y // c) * s) % a == 0


def bezout(x, y):
    if y == 0:
        return (abs(x), 1 if x > 0 else -1, 0)
    g, u, v = bezout(y, x % y)
    return g, v, u - (x // y) * v


def swap_axes(lattice):
    a, s, c = lattice
    height, _, v = bezout(a, s)
    width = a * c // height
    return width, (v * c) % width, height


def canonical(lattice):
    a, s, c = lattice
    reflected = a, (-s) % a, c
    return min(lattice, reflected, swap_axes(lattice), swap_axes(reflected))


def quotient_count(lattice):
    a, _, c = lattice
    size = a * c
    radius = isqrt(size)
    side = range(-radius, radius + 1)
    x, y = min(
        ((x, y) for x, y in product(side, repeat=2)
         if (x or y) and contains(lattice, x, y)),
        key=lambda point: (max(map(abs, point)), sum(map(abs, point)), gcd(*point)),
    )
    width = gcd(x, y)
    x, y = x // width, y // width
    one, u, v = bezout(x, y)
    assert one == 1
    height = size // width
    shear = next(
        s for s in range(width)
        if contains(lattice, s * x - height * v, s * y + height * u)
    )

    def index(column, row):
        wrap, row = divmod(row, height)
        return row * width + (column - wrap * shear) % width

    neighbors = []
    for row, column in product(range(height), range(width)):
        adjacent = {
            index(column + u, row - y), index(column - u, row + y),
            index(column + v, row + x), index(column - v, row - x),
        }
        if index(column, row) in adjacent:
            return 1
        neighbors.append(sum(1 << vertex for vertex in adjacent))

    @cache
    def count(mask):
        if not mask:
            return 1
        bit = mask & -mask
        rest = mask ^ bit
        return count(rest) + count(rest & ~neighbors[bit.bit_length() - 1])

    answer = count((1 << size) - 1)
    count.cache_clear()
    return answer


def stable_residue(m, p, digits):
    fixed_counts = {}
    exact = {}
    for power in range(digits):
        for i in range(power + 1):
            a, c = p**i, p**(power - i)
            for s in range(a):
                representative = canonical((m * a, m * s, m * c))
                if representative not in fixed_counts:
                    fixed_counts[representative] = quotient_count(representative)
                fixed = fixed_counts[representative]
                larger_stabilizers = sum(
                    total for upper, total in exact.items()
                    if contains(upper, a, 0) and contains(upper, s, c)
                )
                exact[a, s, c] = fixed - larger_stabilizers
                assert (fixed - larger_stabilizers) >= 0
                assert (fixed - larger_stabilizers) % (a * c) == 0
    return sum(exact.values()) % p**digits


def torus_trace(side):
    states = [
        mask for mask in range(1 << side)
        if not (mask & (mask << 1))
        and not (mask & 1 and mask & (1 << (side - 1)))
    ]
    compatible = [
        [j for j, right in enumerate(states) if not left & right]
        for left in states
    ]
    trace = 0
    for start in range(len(states)):
        vector = [int(j == start) for j in range(len(states))]
        for _ in range(side):
            vector = [sum(vector[j] for j in row) for row in compatible]
        trace += vector[start]
    return trace


L = Fraction("1.5030480824753322643")
U = Fraction("1.5030480824753322646")
x, y = Fraction("1.503"), Fraction("1.51")
assert x < L < U < y
assert x**6 - x**5 - x**4 + x**2 - 1 > 0
assert y**5 - y**3 - y**2 - y - 1 < 0
a, b, c, d = 1842183127, 1225631534, 2109740390, 1403641317
assert b * c - a * d == 1
assert Fraction(a, b) < L < Fraction(a + c, b + d) < U < Fraction(c, d)
assert b + d == 2629272851

for n in range(2, 8):
    assert quotient_count((n, 0, n)) == torus_trace(n)

assert stable_residue(1, 2, 2) == torus_trace(2) % 4 == 3
for p in range(3, 150, 2):
    if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        continue
    residue = stable_residue(1, p, 2)
    if p <= 7:
        assert residue == torus_trace(p) % p**2
    assert residue % p == 1 and residue != 1
    print(p, (residue - 1) // p, flush=True)

assert stable_residue(3, 2, 2) == torus_trace(6) % 4 == 2
assert stable_residue(2, 5, 2) == 17
assert pow(17, 4, 25) == 21
assert [stable_residue(2, 3, digits) for digits in (2, 3, 4)] == [1, 1, 1]
print("All exact checks passed.")
```

## Dead ends

The low-degree approximant route would need a sequence with $r_n/n\to0$ to apply the prior attempt's transcendence criterion. On the tested prime-power families the degree is quadratic. Along $2\cdot3^k$ the first four $3$-adic digits do not obstruct a cube, but this gives no control of the valuations of prime factors needed to prove a perfect power. On the real side, a fixed interval can exclude bounded-denominator rationals and the Pisot class. Rationals of unrestricted denominator occupy every interval, so this method leaves the algebraicity decision open. The catalog marks the Lean statement as pending. There is no paired Lean module at the revision used here.

## References

- Prior attempt [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md), Claims 2–4. Its degree criterion is sufficient for transcendence. The present perfect-power obstructions apply to specific families and give a different arithmetic constraint.
- Y. Svoray, *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori*, arXiv v2, Theorem 3.4, Theorem 3.24, Proposition 3.25, and §3.26–3.28. The paper establishes pure prime-power stabilization, computes the residues modulo $p^2$ for $p=2,3,5$ in dimension two, and reduces the remaining prime tests to circulants. Claim 2 gives the full digit algorithm for general $m$, and Claim 3 evaluates the tests through $149$ and on mixed periods. Propositions 5.17, 5.20, and 5.21 discuss quadratic units and exact coincidences for Pisot or Salem values. [arXiv v2](https://arxiv.org/html/2608.28332v2)
- J. Dufresnoy and C. Pisot, *Étude de certaines fonctions méromorphes bornées sur le cercle unité. Application à un ensemble fermé d'entiers algébriques*, Ann. Sci. École Norm. Sup., 1955, pp. 70 and 91–92. [Published article](https://www.numdam.org/article/ASENS_1955_3_72_1_69_0.pdf)
- Y.-B. Chan, *Upper bounds on the growth rates of hard squares and related models via corner transfer matrices*, FPSAC 2015, Tables 1–2. The tables give the transferred lower bound of Chan and Rechnitzer and the certified upper bound. For comparison, Liang's Eq. (27) follows exponential interpolation and extrapolation. The enclosure in Claim 1 uses Chan's published tables. [Published proceedings](https://dmtcs.episciences.org/articles/2486/download) · [Liang, arXiv v2](https://arxiv.org/html/2507.04007v2)
- Novelty searches covered hard-square integer relations, Pisot/Salem candidates, and modular or perfect-power properties of torus counts. I found no earlier explicit Pisot exclusion, tabulation of these extra prime tests, or fixed-$m$ quotient algorithm with the cost proved here. The orbit method, the Pisot classification, and the transfer-matrix enclosure are prior results.
