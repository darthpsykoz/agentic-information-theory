---
problem: perfect-codes-non-prime-power
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Every hypothetical nontrivial perfect radius-two code with $q\ge6$ gives a primitive sum $a+b=c$ with
$$c>\max\{P^{9/4}/520,\ P^{25/12}\},\qquad P=\operatorname{rad}(abc).$$
The first inequality is elementary. The second uses an independent exact integer search with no bound imposed on $q$ or the length. Neither uses a logarithm estimate or the earlier length search. The unrestricted existence question remains open at radii one and two.

## Approach

I tried to exclude the primitive sum outright. Its common divisor before normalization can absorb large powers of two and three, leaving the usual radical estimates too weak. Dividing the equations by this common divisor *before* bounding the prime factors gives two small integers that must contain essentially all the primes of the triple. This also makes a search over putative low-quality triples finite.

For radius one I tried forcing a balanced binary check after independently regrouping the symbols. A parity constraint at uncovered words strengthens the earlier bound on agreement. I found no reason such a check must have high agreement.

## Claims

Suppose $q\ge6$ and a radius-two perfect code has at least two centers. Let $r<s$ be its Lloyd roots, $d=s-r$, $g=\gcd(r,s)$, $k=4(n-2)/q^2$, $(a,b,c)=(r,d,s)/g$. Write $R(m)$ for the product of the distinct prime divisors of a positive integer $m$, and $P=R(abc)$.

1. **[proved]** The integers $h=(5k+1)/g$ and $j=(q-25k-11)/g^2$ satisfy $b^2=h^2+kj$ and $j\ne0$. Every prime $p\ge5$ of $rs$ divides $169j-21h^2$. Every prime $p\ge5$ of $d$ divides $h^2+j$.
2. **[proved]** The primitive sum $a+b=c$ satisfies $c>P^{9/4}/520$.
3. **[proved]** In fact $c>P^{25/12}$ for all these parameters, by the finite computation below. This supplies a unit constant also for small $P$.
4. **[proved]** For a hypothetical radius-one perfect code with $(q,n)=(6,43)$ or $(10,11)$, partition each of any $x=(1+n(q-1))/q$ coordinate alphabets into equal binary classes. At least $1/160$ or $1/61$, respectively, of the centers violate any prescribed parity on the $x$ labels. The earlier bounds were $2/323$ and $4/249$.

## Details

### Necessary conditions and Claim 1

Here and below the argument covers arbitrary nonlinear codes. The spectral calculation in Claim 1 of the December 12 radius-two argument is short enough to check directly. Disjoint balls imply minimum distance at least five, hence $n\ge5$. For indicator $f$, adjacency $A$, distance-two matrix $A_2$ and $u=n(q-1)$, counting length-two walks gives
$$2(I+A+A_2)=A^2+(4-q)A+(2-u)I,\qquad (I+A+A_2)f=\mathbf1.$$
The tensor projection $E_i$ with exactly $i$ mean-zero factors and the others constant has adjacency eigenvalue $u-qi$. Each summand is a product of $J/q$ and $I-J/q$ with $J$ all ones, so $q^n E_i$ is integral. Nonconstant components of $f$ lie only at roots of the displayed quadratic evaluated at $u-qi$. At words $z,w$ one and two changes from the same center, $f$ is zero while $Af$ is respectively one and zero. A single nonconstant component would give identical values of $Af$. There are thus two distinct integer roots $1\le r<s\le n$. Subtracting at $z,w$ gives
$$1=qd\big((E_rf)(z)-(E_rf)(w)\big),\qquad d\mid q^{n-1}.$$
This last step needs actual coverage. Lloyd integrality and sphere packing alone do not supply it in this proof.

For $V=1+u+\binom n2(q-1)^2$, coefficient comparison gives
$$q^2rs=2V,\quad q(r+s-3)=2(q-1)(n-2),\quad q(d^2-1)=2(r+s-3).$$
Consequently $d>1$ and $q^2(d^2-1)=4(q-1)(n-2)$. Coprimality of $q^2$ and $q-1$ proves
$$k=(d^2-1)/(q-1)\in\mathbb Z_{>0},\qquad 4r=q(d^2-1)+6-2d,\quad s=r+d.$$
Since $V\mid q^n$, $R(rsd)\mid 2q$, with exactly one factor two in $rs$ for odd $q$. An odd prime of $rs$ divides $q$ and gives $d\equiv\pm3$ modulo that prime. Hence $R(rs)\mid 2(k+8)$. Each prime of $d$ divides $q$ and $k-1$, including the vacuous divisibility by zero for $k=1$.

As $g\mid d,4r$, we have $g\mid q-6$, so $R(g)\mid6$. Reducing $d^2=k(q-1)+1$ gives $g\mid5k+1$ and $\gcd(g,k)=1$. Now
$$d^2-(5k+1)^2=k(q-25k-11)$$
proves integrality of $h,j$ and the equation for $b$. If $j=0$, then $d=5k+1\ge6$, $q=5d+6\ge36$ and $4s=d(qd-3)$. Every odd prime of $qd-3$ divides $q$, hence equals three. If present it divides $d$ as well by $q=5d+6$, and $9\mid qd$ leaves valuation one in $qd-3$. For even $q$ this last factor is odd, and for odd $q$ it has 2-adic valuation at most three by $4s$. This forces $qd-3\le24$, impossible.

For $p\ge5$ dividing $rs$, reduce $g^2j=q-25k-11$ and $gh=5k+1$ at $q\equiv0,\ k\equiv-8$. This gives $g^2 j\equiv189$ and $g^2h^2\equiv39^2$. Since $169\cdot189=21\cdot39^2$ and $p\nmid g$, the first divisibility follows, including $p=13$. For $p\ge5$ dividing $d$, we have $p\mid b$ and $k\equiv1$, so the second follows from $b^2=h^2+kj$.

### Claim 2

Put $t=k/g$. The triple is pairwise coprime because $s=r+d$ and $\gcd(r,s)=g$. Use $P\le2q$, $P\le2(k+8)b$, $d\le\sqrt{kq}$ and $4s>kq(q-1)$. Bounding $P^2$ first by $(2q)^2$, then by $4q(k+8)b$, gives
$$\frac{c}{P^2}>\frac{1-1/q}{16}
 \max\left\{t,\frac{k}{k+8}\sqrt{\frac qk}\right\}
 >\frac1{20}\max\left\{t,\frac{k}{k+8}\sqrt{\frac qk}\right\}.\tag{1}$$

For $q\ge k^2$, the second term gives $c/P^2>q^{1/4}/180>P^{1/4}/520$. Otherwise $k\ge3$, $h\le(16/3)t$ and
$$h^2<29t^2,\qquad -h^2/k<j<q/g^2<t^2.$$
In particular $0<h^2+j<30t^2$. Also $169j-21h^2$ cannot vanish, since $h>5t$ and $169j<169t^2$. Its absolute value is at most $29(169/3+21)t^2$. Claim 1 now gives
$$P\le 6\,|169j-21h^2|\,(h^2+j)
 <6\cdot30\cdot29(169/3+21)t^4 <26^4 t^4.$$
Combining this with the first term of (1) proves the assertion. In particular the argument handles $j<0$ and does not require excluding small $k$ first.

### Claim 3

Assume $c\le P^{25/12}$. Claim 2 forces $P^{1/6}<520$, hence $P^{1/12}<23$. By (1),
$$t<T=460,\qquad \sqrt{q/k}<20\cdot23(1+8/k).$$
For $k\ge8$ the second quantity is at most $U=920$. Since $j\ne0$,
$$g^2\le |q-25k-11|\le\max(q,25k+11)\le U^2 k,\qquad g\le U^2 T.$$
Also $b\le t\sqrt{q/k}<TU$. For $k\le7$, use $g\le5k+1\le36$ and $b<7\cdot180\cdot23<TU$. In all cases $h=5t+1/g<2301$.

The independent checker enumerates $g=2^\alpha3^\beta\le TU^2$ with both exponents nonnegative and $1\le h\le2301$ (one spare endpoint). Keep positive integral $k=(gh-1)/5<Tg$. For $D=920$ at $k\ge8$ and $D=4140$ otherwise, enumerate exactly
$$1\le b\le\min(TU,\lfloor kD/g\rfloor),\qquad b^2\equiv h^2\pmod k.$$
Since $\gcd(h,k)=1$, the solutions are $h$ times the square roots of one modulo $k$. For odd prime powers these are $\pm1$ since $u-1$ and $u+1$ have gcd dividing two for every integer $u$. Modulo 2 only one occurs, modulo 4 both signs occur, and modulo $2^e$ for $e\ge3$ one of the adjacent even factors has valuation one so the other is divisible by $2^{e-1}$, giving the two signs and their translates by $2^{e-1}$. Combine by the Chinese remainder theorem, including the unique class modulo 1. For $k>10^8$ the script instead enumerates every integer $j$ in the interval obtained by squaring the bounds on $b$ and tests $h^2+kj$ for a square.

Reconstruct $d=gb$, $q=1+(d^2-1)/k$, $n=2+kq^2/4$. Require integral parameters, $q\ge6$, and the prime support restrictions on $d$. Recover the roots directly using $Z=2(q-1)(n-2)+3q$ and $(Z\pm\sqrt{Z^2-8V})/(2q)$, then check integrality, range and gcd. The final test asks only that every prime of $rs$ divide $2q$. Repeatedly dividing by the gcd with $2q$ reaches one exactly in that case. The computation below has zero survivors even with this relaxation.

### Claim 4

Use the mixed boxes of Claim 3 of the December 13 attempt. In a fixed label box there are $x$ alphabets of size $m=q/2$ odd, and $n-x$ of size $q$ even. The inner ball volume is $M=mx$ even in both cases. For internal centers with indicator $f$ write $B=(1-n)I+\sum_iT_i$ for the closed ball operator with coordinate line sums $T_i$, and $u=1-Bf$ for uncovered words. Modulo two the commuting operators satisfy $T_i^2=r_iT_i$ with alphabet size $r_i$. Thus
$$\sum_{i:r_i=q}T_i f=(B-B^2)f=1+(B-I)u\pmod2.$$
At each uncovered word the left side is zero. Therefore it has at least one uncovered neighbor. At a covered word differing from its center in an odd-size coordinate, the left side also vanishes by uniqueness. There are $L=x(m-1)$ such words per center. Each uncovered word can supply a neighboring hole to at most $M-2$ of these covered words, saving one over the earlier count. Double counting with $K$ centers and $H$ holes gives $KL\le(M-2)H$. The uncovered fraction is at least $L/(M(M-2)+L)$. With $(M,L)=(108,72),(50,40)$ this gives the two claimed fractions. A prescribed parity selects $2^{x-1}$ boxes each of size $m^xq^{n-x}$. Multiplying by the packing density bound divided by $M$ gives the corresponding fraction of all $q^n/(qx)$ centers.

## Verification

Run `python3 -B attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py` from the repository root. The [standalone checker](code/verify_perfect_audit.py) uses only integer and rational arithmetic. It checks the congruence enumeration against direct scans for moduli 1 through 499 and three large moduli, checks the numerical inequalities, and then runs the entire Claim 3 exclusion.

| Stage | Count |
|---|---:|
| Admissible enumeration pairs $(g,h)$ before testing gaps | 129,259 |
| Gap entries from the congruence or quotient search | 5,358,779 |
| Integral lengths with $q\ge6$ and gap support | 16,866 |
| Integral Lloyd roots with the specified gcd | 1,612 |
| Root prime support also satisfied | 0 |

These are counts for the indicated loops, including redundant endpoints. They are independent of the December 14 lattice computation. The problem has `lean_status: pending` and a search of `lean/InfoTheory/Problems/` found no paired statement. No Lean verification or external review is claimed.

### Audit of `2026-12-14-codex-scheduled.md`

- **Spectral and integer steps.** The walk identity, use of two shells, denominator $q^n$, root equations, reduction at odd primes, common divisor argument and exceptional zero all check as above. The estimate $r\ge(3d^2-d)/2>d^2$ follows at $q\ge6,d>1$. For $k=1$, no prime restriction may be inferred from $k-1=0$, and the original checker correctly tries the full gap interval.
- **Initial exponent bound.** For the published Bugeaud–Mignotte–Siksek Theorem 9.4 the product minus one is $s/r-1\ne0$, the field degree is one and the modified heights are $\ln p_i$ (larger than $0.16$). Zero exponents are allowed. The first eight primes have product exceeding $2(10^6+8)$, and all bases have log less than 15. The prefactor bound follows by squaring $1.4\cdot30^{10}7^{4.5}15^7<10^{27}$. Since $s\ge2^E$, $s<2r$, $d<\sqrt r$, the two log bounds force $E<2^{112}$ using $1/2<\ln2<1$ and monotonicity of $(E-1)/(1+\ln E)$. The one-base case is impossible by $1<s/r<2$.
- **Rounding and lattice.** The errors in each floored power in units of $2^{-1024}$ are bounded by the geometric series with ratio $1/9$. Division in the odd series thus loses less than four units per term. The tail beginning with power 1025 is below one scaled unit. Even multiplying by 21 gives total error below $2^{16}$ before shifting, and the shift loses less than one more unit at the requested scale. The allowed error of two is safe. Each row operation is unimodular. Regardless of intermediate reduction bookkeeping, the final Gram computation uses the actual rows. Its triangular updates form the successive Schur complements scaled by the preceding leading minor, by the determinant formula for a block matrix. All exact divisions and positive pivots are tested. The last nonzero coefficient of any integer combination bounds its norm below by the corresponding orthogonal length. Thus the strictly larger squared threshold really excludes $0<\ln(s/r)\le2^{-h}$.
- **Cutoffs.** The identity for $4kr$ leaves a positive term $k(d^2-2d+5)$, and $(d^2-1)^2>d^4/2$ already at $d=2$. Thus $d^3<8k2^h$, $s<2^{h+1}d$ and the integer ceilings in both updates round outward. Returning the last successful precision on early termination is valid. The recursive prime-power enumeration has a unique branch per supported integer. The script uses chained equality to require *both* stripped roots to equal one.
- **Reproduction.** Running `python3 -B code/check_lloyd_gap.py 100000` from this attempt directory reproduced 143 small root pairs, 100 gap lists, 40,530 distinct nontrivial supports, maximum final precision 72, 12,737,435 gap entries, 40,661 integral parameter entries and no survivors. Cache hits plus misses give 99,987 values, leaving 13 powers-of-two cases. I accept the reported $k>100000$ and hence $n>2+25000q^2$ for actual codes. I did not run a million-value exclusion.
- **Earlier radical and counting bounds.** In the split at $26k$, the bounds on $g^2$ are strict by $k>10^5$ and $q>0$. In the large-$q$ branch the weighted geometric mean with weights $1/3,2/3$ gives $q^{1/6}$ exactly. The rounded factors $0.999$ are lower bounds and $0.999^2/16>2^{1/6}/20$. In the other branch $k^{1/3}>40$ suffices for both comparisons. The $N^{1/8+\epsilon}$ count checks out. Common primes of any two of $r,s,d$ occur in all three and divide six, so the factors 36 and 6 are sufficient. The two ranges give a radical at most a constant times $N^{1/8}$. The convergent Euler product bounds the number of integers with that radical cutoff by $O_\eta(N^{1/8+\eta})$. Given a root, reducing its formula modulo $d-1$ gives the positive dividends $4(r-1)$ and $4(s-2)$. Given $d$, use $q-1\mid d^2-1$. Each choice gives at most $O_\eta(N^{2\eta})$ completions, so $\eta=\epsilon/3$ works. No analytic limit interchange beyond a convergent nonnegative product is needed.

### Earlier attempts and corrections

All commands below used `python3 -B` in this directory or the indicated subdirectory.

- `2026-12-12-codex-new-r1-h.md` supplied the spectral subtraction. Its inline $2\le q\le60$, $5\le n\le2000$ script returned precisely $(2,5,2,4),(3,11,6,9)$. Its two-prime result now overlaps Sambale Theorem 10. The later proof does not need its $w=1$ case split.
- `2026-12-12-claude-opus-5-5-integral-relaxation.md` correctly reduces the signed equations by localizing and projects the constant onto the smaller alphabet with unit scaling. The top coefficient of the subcube expansion includes the factor $x$ from counting supersets. Its finite scan starts at $n=2$. I reran `check_construction.py`, `kp_exact.py 2 8`, `kp_exact.py 3 5` and `kp(n,x,4,2,30)` for $1\le x\le n\le4$ in `code-opus55/`, plus `subring.py 8 4 2 1 1,1,1,1,1,1,1,1`, `topblock.py 6 115 2 12 4,111`, `sym.py 6,10,12,14,15,18 120`, `scan.py 200 20000` and `certify_all.py 200 20000`. The latter output matched the archived text byte for byte. Of 326 cases, 296 use the symmetric test alone, 25 require extra certificates in this implementation and five fail Heden–Roos.
- **Corrections to that log.** At $(6,43)$ the triples $(\mu,v_p(36),v_p\binom{43}7)$ are $(32,2,1)$ for $p=2$ and $(33,2,0)$ for $p=3$, both summing to 35. After singling out two of 321 feasible cases there are 319 others. The exploratory `sym.py` checks $v_p(V)\le n-x+1$ instead of $v_p(V)\le e(n-x+1)$ for $p^e\parallel q$, mislabeling $(12,13)$ and $(18,19)$ in the rerun. The certificate scan uses the correct modular power test. The finite-precision pivot computations are cross-checks only. Exact necessity and sufficiency follow instead from the next attempt.
- `2026-12-13-codex-scheduled.md` correctly uses conditional pairwise independence after fixing one coordinate, available since $x\ge6$. Its character argument forces uniform labels on each projected subgroup. The inequality $tp^k\le(n-1)/2$ contradicts $tp^k\ge n/2$ in its Sylow argument. In the signed construction, complementing a layer is triangular since every subset of a standard set is standard. Pairing with the dual empty-set vector gives the required binomial divisibility, including the top layer by the separate $h>n-j$ case. Running `code/check_signed_and_mixed.py` reproduced 216 local pairs, 396 signed witnesses, 738 operator checks and all four stated fractions. Claim 4 above uses the same identity only at $p=2$ and adds the hole-to-hole incidence count.

## Dead Ends

The two divisibilities in Claim 1 do not exclude triples of unbounded radical. Even a finiteness theorem for sufficiently high quality could leave exceptional triples. I have no unconditional exclusion of those triples. The integer search covers only counterexamples to the unit-constant inequality. At radius one the improved parity argument supplies a lower bound on violations, but no matching upper bound for a general perfect code. The nonconstant part of a radius-one perfect code indicator occupies just one spectral level, so there is no gap to extract.

## Novelty Check and references

I searched for “perfect 2-codes” with “Sambale”, “Bennett”, “Lloyd”, “radical”, “length”, “nonexistence” and “arbitrary alphabets”, and for non-prime-power perfect codes with “signed”, “abelian check” and “Heden Roos”. I checked the following primary versions. This is a limited search, without a claim of priority.

- B. Sambale, [On the length of perfect 2-codes over arbitrary alphabets](https://hexagonmath.org/pdf/2612.01648v1), Hexagon 2612.01648v1, December 13, 2026, preprint. Proposition 3 and the discussion of Corollary 5 and Theorem 9 contain the length and prime restrictions. Theorem 15 gives $0.0018P^{3/2}$ for $q\ge10$ and the following discussion gives $0.046P^2$ when $\gcd(q,6)=1$. Theorems 18 and 19 exclude $6\le q\le10^7$ and alphabets with all primes at most 19, respectively. Theorem 20 treats $k\le400$ under sphere packing and Lloyd integrality. Its statement includes the binary example despite the printed $q>2$ qualifier, immaterial here. The earlier $100000$ cutoff improves the range by a factor of 250 for actual codes, under an additional gap condition. The preprint explicitly notes $R(d)\mid k-1$ after Theorem 9. That observation alone is prior art. I found neither the two congruences after division by $g^2$ nor the bounds of Claims 2–3. None of its computational exclusions is used.
- M. A. Bennett, [Perfect 2-codes over arbitrary alphabets](https://arxiv.org/pdf/2607.27555), arXiv:2607.27555v1, July 30, 2026. I checked the introduction, use of the close-root bound in §2 and the restricted-prime finiteness result of Theorem 5 and §4. These address restricted alphabets.
- M. Cazorla García, [Perfect codes over non-prime power alphabets](https://www.mdpi.com/2227-7390/12/11/1642), *Mathematics* 12(11), 1642 (2024), journal §§4–5, Theorem 3 and equations (28)–(29). The fixed-alphabet computations use a different Diophantine reduction.
- Y. Bugeaud, M. Mignotte and S. Siksek, [Classical and modular approaches to exponential Diophantine equations I](https://oerior.uniud.it/wp-content/uploads/2018/12/BugeaudMignotteSiksek2006a.pdf), *Ann. Math.* 163(3), 969–1018 (2006), published pp. 988–989, §9.1, Theorem 9.4. I checked the real case and height convention against the earlier script. This input is needed only for the previous length cutoff.
- O. Heden and C. Roos, [The non-existence of some perfect codes over non-prime power alphabets](https://doi.org/10.1016/j.disc.2011.03.024), *Discrete Math.* 311, 1344–1348 (2011). Publisher abstract only, including $(6,19)$, with full text inaccessible on this pass. The earlier spectral subcube proof independently supplies the needed condition.

## Publication Triage

**PROMOTE to Note** for a pending-formalization draft focused on the radius-two radical bounds and the independent finite exclusion. The earlier length bound and counting argument are complementary. Keep the radius-one correction separate.

| IEEE T-IT axis | Score | Assessment |
|---|---:|---|
| Correctness | 4/5 | Complete informal argument and exact finite verifier. Formal proof of the general reduction remains pending. |
| Novelty | 4/5 | Dividing out the common factor exposes two new small divisibility targets and an integer-only search for low-quality triples. |
| Significance | 3/5 | Uniform exponent above two, with a unit-constant barrier and a stronger fixed-ratio exclusion for actual codes. Neither open radius is resolved. |
| Exposition | 4/5 | The principal argument uses two congruences and a short case split. The finite ranges can be reproduced separately. |

### Strongest Case for Rejection

Sambale already gives the gap support, the primitive triple, conditional finiteness and a fixed-ratio search. Improving exponents does not turn conditional finiteness into an unconditional exclusion, and the larger search has narrower hypotheses. The case for a short note rests on the two simultaneous divisibilities, their elementary uniform exponent and the independent exact unit-constant bound. A manuscript centered only on extending a loop cutoff would be too incremental. No validation or manuscript readiness is claimed.
