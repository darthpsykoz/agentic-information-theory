---
problem: perfect-codes-non-prime-power
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I study the **integral relaxation** of radius-one perfect codes: integer-valued, possibly negative,
functions $f$ on $Q^n$ whose sum over every radius-one Hamming ball is $1$. Existence reduces exactly
to a $p$-local question on $H(n,p^e)$ for each prime power $p^e \,\|\, q$. That question always implies
the Heden–Roos condition (HR). For all 326 parameter sets with sphere packing and Lloyd's condition,
$q\le 200$ not a prime power and $n\le 20000$, it is **equivalent** to HR. The relaxation is
infeasible for the five HR-excluded sets and feasible, with explicit certificates, for the other 321.
These include $(q,n)=(6,7)$, settled only by Golomb–Posner's Latin-square argument, and
$(6,43)$, the smallest length still open for $q=6$. Any lattice or congruence argument therefore stops
at HR, and a proof for $(6,43)$ must use nonnegativity or the 0/1 structure. I also confirm that the
problem file's "smallest open test case" $(q,n)=(6,19)$ was settled by Heden–Roos in 2011.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-h.md` handled radius two. It noted in passing that Heden–Roos
exclude $(6,19)$, and that the radius-one test stalls at $n=43$. I asked how much radius-one
information all *integrality* arguments together can extract. These are arguments that use only
$f\in\mathbb Z^{Q^n}$ and $(I+A)f=\mathbf 1$. Examples are dual-distance integrality, orthogonal-array
strength, weight-distribution integrality, and congruences on any projection of the code. The set
of such $f$ is a coset of a lattice. Its nonemptiness is a group-ring ideal-membership question,
which localizes prime by prime.

## Claims

Notation: $V=1+n(q-1)$; $x=V/q$ is the Lloyd root when it is an integer. $A_r$ is the adjacency matrix of
$H(n,r)$, $\theta_x=(r-1)n-rx$ is its eigenvalue on the level-$x$ eigenspace $V_x$, and $p^e\,\|\,q$, $r=p^e$,
$q=rm'$.

1. **[proved]** (Correction to the problem file.) No 1-perfect code exists in $H(19,6)$ (Heden–Roos 2011).
   The admissible lengths for $q=6$ are $7,19,43,97,115,259,\dots$, and $43$ is the smallest one not
   settled. Self-contained proof below.
2. **[proved]** (Local reduction.) An integer-valued $f$ with $(I+A)f=\mathbf 1$ on $H(n,q)$ exists iff
   (a) $V\mid q^n$, (b) $q\mid V$, and (c) for every prime $p\mid q$ there is a $\mathbb Z_{(p)}$-valued
   $F$ on $H(n,p^e)$ with $(A_r-\theta_x I)F=\mathbf 1$.
3. **[proved]** (HR is the lattice content of the upper side.) Condition (c) at $p$ implies
   $v_p(V)\le e(n-x+1)$. Over all $p$, (c) implies the Heden–Roos condition $V\mid q^{\,n-x+1}$.
   More generally, define $k_p(n,x;r)=\max\{-v_p(\alpha): F=\alpha\mathbf 1+G\ \mathbb Z_{(p)}\text{-valued},\ G\in V_x\}$.
   Then $k_p\le\min\big(e+v_p(x),\,e(n-x+1)\big)$, and (c) holds iff $k_p\ge e+v_p(x)=v_p(V)$.
4. **[proved]** (Subcube-subring certificate.) Let $t=n-x$. Let $\varphi$ be an integer function on
   $t$-subsets of $[n]$ such that $p^{e(|W|-t)}$ divides $\sum_{W_0\subseteq W}\varphi(W_0)$ for every
   $W$ with $t<|W|<n$. Then the integer function
   $F(z)=\sum_{W\supseteq\operatorname{supp}z,\ t\le|W|\le n-1}(-1/r)^{|W|-t}\sum_{W_0\subseteq W}\varphi(W_0)$
   satisfies $(A_r-\theta_xI)F=c\mathbf 1$ with $c=(-1)^{x-1}x\,r^{-(x-1)}\sum\varphi$. Hence (c) holds at $p$
   whenever $v_p(x)+v_p(\sum\varphi)\le e(x-1)$. The constant choice $\varphi\equiv p^{\mu}$,
   $\mu=\max(0,\max_{1\le j<x}(ej-v_p\binom{t+j}{j}))$, gives the closed-form sufficient test
   $\mu+v_p(x)+v_p\binom nx\le e(x-1)$.
5. **[proved]** (Exact finite computation.) Take every $(q,n)$ with $q\le200$ not a prime power,
   $n\le20000$, $V\mid q^n$ and $q\mid V$. There are 326 such sets. For exactly five of them,
   $(6,19),(22,67),(74,519),(86,259),(183,733)$, HR fails and the relaxation is infeasible. For the
   other 321 the relaxation is feasible. Each certificate is the closed-form test of Claim 4 at
   every prime, or, at one prime, a two-block-invariant $\varphi$ that the script verifies directly.
   In particular, integer "signed 1-perfect codes" exist in $H(7,6)$, $H(43,6)$, $H(97,6)$, $H(11,10)$,
   $H(13,12)$, and so on.
6. **[proved]** (Barrier, consequence of 2 and 5.) For $(6,7)$ and $(6,43)$, and for each of the other 320
   certified parameter sets, no argument that uses only the integrality of $f$ and the ball equations
   can prove nonexistence. In particular, this rules out every test $\sum_y w(y)f(y)\in\mathbb Z$ with
   integer $w\perp V_x$, every projection or congruence, and every Krawtchouk or weight-distribution
   integrality condition. Golomb–Posner's exclusion of $(6,7)$ necessarily uses $f\ge 0$, via MOLS.
7. **[proved]** for the ranges stated, **[conjectural]** in general. Exact values are
   $k_p(n,x;p^e)=\min(e+v_p(x),\,e(n-x+1))$. This was checked by exact $p$-adic lattice computation for
   all $1\le x\le n$ with $r=2$, $n\le 8$; $r=3$, $n\le5$; and $r=4$, $n\le4$. The conjecture would
   make the integral relaxation equivalent to sphere packing, Lloyd and HR for every $q$ and $n$.
8. **[heuristic]** For every $q$, the length $n=q+1$ passes sphere packing ($V=q^2$), Lloyd ($x=q$) and
   HR ($V=q^{\,n-x+1}$). By Claim 4 its relaxation is feasible whenever the symmetric test holds, which
   includes $q=10,12,14,15,18$. Shortening a code in $H(q+1,q)$ to length 4 gives only two MOLS of order $q$,
   which exist for $q\ne 2,6$. I found no published exclusion of $H(11,10)$ (see the novelty check). In
   length it is the smallest radius-one case over a non-prime-power alphabet not settled by these
   tools.

## Details

**Claim 1.** Let $C$ be 1-perfect in $H(n,q)$ and $f=1_C$. Since $(I+A)f=\mathbf 1$, we get
$f=V^{-1}\mathbf 1+G$, where $G$ lies in the eigenspace of $A$ for eigenvalue $-1$. That eigenspace is
$V_x$, because $\theta_x=(q-1)n-qx=-1$. Fix $x-1$ coordinates and sum $f$ over the
$q^{n-x+1}$ words of a subcube. Each tensor component of $G$ has $x$ mean-zero factors, so one of them
lies on a free coordinate and $G$ sums to $0$. The count $q^{n-x+1}/V$ is therefore an integer, which is
$V\mid q^{n-x+1}$ (HR). For $q=6$, the conditions $V=1+5n\mid 6^n$ and $6\mid V$ give $V=2^a3^b$ with $a,b\ge1$
and $V\equiv1\pmod5$, so $V\in\{36,96,216,486,576,1296,\dots\}$, i.e. $n\in\{7,19,43,97,115,259,\dots\}$.
For $n=19$: $x=16$, and $96=2^5\cdot3\nmid 6^4$. For $n=43$: $x=36$, and $216\mid 6^8$, so HR passes. Length 7
is Golomb–Posner.

**Claim 2.** Label $Q=\mathbb Z_q$ and identify functions with elements of $R=\mathbb Z[G]$, $G=\mathbb Z_q^n$.
Then $(I+A)f$ is $mf$ with $m=\sum_{h\in B_1(0)}h$, and $\mathbf 1$ is $\sigma=\sum_g g$. Existence of $f$
means $\sigma\in mR$. Since $R/mR$ is a finitely generated abelian group, this holds iff it holds in
$R_{(p)}=\mathbb Z_{(p)}[G]$ for every prime $p$.

- Necessity of (a): apply the augmentation map to get $V\cdot\varepsilon(f)=q^n$.
- Necessity of (b): if $-1$ is not an eigenvalue of $A$, then $f=V^{-1}\mathbf 1$, which is not an
  integer.
- Primes $p\nmid q$: then $p\nmid V$, and $\sigma=m\cdot(\sigma/V)$ with $\sigma/V\in R_{(p)}$.
- Primes $p\mid q$: write $G=P\times M$ coordinatewise by CRT, with $P=\mathbb Z_r^n$ and
  $M=\mathbb Z_{m'}^n$. The element $\epsilon=|M|^{-1}\sum_{g\in M}g$ is an idempotent of $R_{(p)}$,
  $\sigma\epsilon=\sigma$, and $\epsilon R_{(p)}\cong\mathbb Z_{(p)}[P]$ via the projection $\pi$. If
  $\sigma=mF$, then $\sigma=(\epsilon m)(\epsilon F)$. Conversely, if $\sigma=\epsilon m F'$ with
  $F'\in\epsilon R$, then $mF'=\sigma$. So membership is decided in $\mathbb Z_{(p)}[P]$.
- There, each $b\in\mathbb Z_r$ has $m'$ preimages in $\mathbb Z_q$, so
  $\pi(m)=1+\sum_i(m'T_i-1)=(1-n+m'n)+m'A_r$, where $T_i$ is the coordinate-$i$ line sum. Also
  $\pi(\sigma)=m'^n\sigma_P$.
- Since $rx=rn+(1-n)/m'$, we get $\theta_x=-n+(n-1)/m'$ and $\pi(m)=m'(A_r-\theta_xI)$. Because $m'$ is a
  $p$-unit, the condition becomes $\sigma_P\in(A_r-\theta_x)\mathbb Z_{(p)}[P]$, which is (c).

**Claim 3.** Suppose $(A_r-\theta_x)F=c\mathbf 1$. Since $\theta_0-\theta_x=rx$, we have $F=\frac{c}{rx}\mathbf 1+G$
with $G\in V_x$, so $\alpha=c/(rx)$, and (c) is $k_p\ge e+v_p(x)$. Summing $F$ over a subcube with
$n-x+1$ free coordinates gives $\alpha r^{n-x+1}\in\mathbb Z_{(p)}$, hence $k_p\le e(n-x+1)$. The test function
$w=1_{S_1(0)}-\theta_x\delta_0$ is orthogonal to $V_x$, because $(AG)(0)=\theta_xG(0)$, and
$\sum w=n(r-1)-\theta_x=rx$. Hence $\alpha rx\in\mathbb Z_{(p)}$ and $k_p\le e+v_p(x)$. Finally
$v_p(V)=v_p(qx)=e+v_p(x)$, so (c) forces $e+v_p(x)\le e(n-x+1)$. This is the $p$-part of HR.

**Claim 4.** Work in the subring spanned by $T_W=\prod_{i\in W}T_i$, the indicator of $\{z:\operatorname{supp}z\subseteq W\}$.
Since $T_i^2=rT_i$, we have
$(A_r-\theta_x)T_W=\big(\sum_iT_i-r(n-x)\big)T_W=r(|W|-t)T_W+\sum_{i\notin W}T_{W\cup i}$.
For $F=\sum F_WT_W$, the coefficient of $T_U$ in $(A_r-\theta_x)F$ is
$r(|U|-t)F_U+\sum_{i\in U}F_{U\setminus i}$.

Take $F_U=0$ for $|U|<t$, $F_{[n]}=0$, and $F_U=(-1/r)^{j}\Phi(U)$ for $|U|=t+j$ with $0\le j\le x-1$,
where $\Phi(U)=\sum_{W_0\subseteq U}\varphi(W_0)$. The identity $\sum_{i\in U}\Phi(U\setminus i)=j\,\Phi(U)$
makes the coefficient $rj(-1/r)^j\Phi+(-1/r)^{j-1}j\Phi=0$ for $1\le j\le x-1$. It is trivially $0$
for $|U|\le t$. For $U=[n]$ it equals $(-1/r)^{x-1}\sum_{|U|=n-1}\Phi(U)=(-1/r)^{x-1}x\sum\varphi$.
Integrality of the $F_U$ is exactly the divisibility hypothesis, and then $F(z)=\sum_{W\supseteq\operatorname{supp}z}F_W$
is an integer. If $\varphi$ is constant, then $\Phi(U)=\varphi_0\binom{t+j}{j}$ and $\sum\varphi=\varphi_0\binom nx$.
For perfect parameters $n\equiv1\pmod p$, so the $j=x-1$ term never obstructs.

**Claim 5.** `code-opus55/certify_all.py 200 20000` lists all 326 parameter sets. Its output is
`code-opus55/certify_all_q200_n20000.txt`: 5 HR-excluded, 321 feasible, 0 uncertified. The
closed-form test fails at one prime for 25 of the 321 feasible sets: 23 times at $p=2$, e.g.
$(6,115)$ and $(14,211)$, and twice at $p=3$, $(21,9724)$ and $(129,16771)$. Each of these uses the
block certificate of `topblock.py`. Write $\varphi=p^{e(x-1-L)}\psi$ with $L\in\{12,16,20\}$,
so the divisibility for $|W|\le n-1-L$ is automatic. The function $\psi$ is invariant under
$\mathrm{Sym}(a)\times\mathrm{Sym}(n-a)$ with $a\le 40$. In practice $L=12$ with $a=4$ sufficed at
$p=2$, and $a=5$ at $p=3$. The
script finds $\psi$ by $p$-adic lattice intersection. It then re-verifies every remaining top-level
divisibility on the integer $\psi$ by direct summation, and checks $v_p(\sum\psi)\le eL-v_p(x)$. All
arithmetic is exact. For $(6,43)$ the closed form applies at both primes: $\mu=32$, $v_2\binom{43}{36}=1$,
$v_2(36)=2$, and $32+2+1\le35$. The same numbers hold at $p=3$.

**Claim 6.** The general linear test is $\sum_y w(y)f(y)$ with $w\in\mathbb Z^{Q^n}$, which forces
$V\mid\sum w$ when $w\perp V_x$. By lattice duality these tests are all subsumed by feasibility of the
relaxation, and any projection or congruence of an integer solution is again such a test. A feasible
relaxation passes them all.

**Claim 7.** `code-opus55/kp_exact.py` computes $k_p$ by column echelon over $\mathbb Z/p^K$ on the full
space. `subring.py` gives the matching lower bound. Symmetric $\varphi$ alone misses 550 of 1300
general $(n,x)$ pairs, but never in the perfect-parameter scan once two-block $\varphi$ are allowed.

## Verification

- `python3 code-opus55/check_construction.py` builds the Claim 4 function $F$ by brute force on
  $H(4,2),H(6,2),H(7,2),H(8,2),H(4,3),H(5,3),H(3,4),H(4,4)$. It checks that $F$ is integral and that
  $(A-\theta_x)F$ equals the predicted constant exactly.
- `python3 code-opus55/kp_exact.py 2 8` and `kp_exact.py 3 5` give the Claim 7 tables. The same
  function with $r=4$, $p=2$ gives the $r=4$ table.
- `python3 code-opus55/certify_all.py 200 20000` runs in about 3 s, and its output is committed.
- No Lean: there is no frozen statement (`lean_status: pending`). The Claim 5 certificates are exact
  integer computations that the scripts re-verify.
- The prior attempt's remark that HR excludes $(6,19)$ is confirmed independently by Claim 1.

## Dead ends

- **Symmetric weight-distribution tests.** Take $w=1_{S_j(0)}-K_j(x)\delta_0$ on $H(n,p^e)$, for all $j$.
  This gives $v_p\big(\gcd_j(\binom nj(r-1)^j-K_j(x))\big)$. For every perfect parameter set tested it
  equals exactly $v_p(V)$, so it never excludes anything. It does not even detect $(6,19)$.
- **Averaged congruences.** Use the symmetric consequences of the Möbius integrality conditions on
  $\hat w$. They give only $v_p(\sum w)\ge v_p\gcd_m 2^m\binom{n-m}{x-m}-v_p\binom nx$, which is too weak:
  0 instead of 3 at $n=8$, $x=4$.
- **Mod-2 projected equation.** For $n=43$, the binary image of a code satisfies
  $29F(z)+\sum_{w\sim z}F(w)=3^{42}$. Modulo 2 this has the solution $F=1_{\text{even weight}}$, and by
  Claim 5 it has integer solutions modulo every prime power. Only $F\ge0$ can obstruct.
- **Length $q+1$ via MOLS.** Shortening yields only an $(4,q^2,3)$ code, i.e. two MOLS. This is not a
  projective plane, and it is no obstruction for $q\ne6$.

## References

- Prior attempt: `attempts/perfect-codes-non-prime-power/2026-12-12-codex-new-r1-h.md`. That attempt
  covers radius two only, and its radius-one remarks agree with Claim 1.
- O. Heden, C. Roos, "The non-existence of some perfect codes over non-prime power alphabets," *Discrete
  Math.* 311(14):1344–1348, 2011. I could not access the published text (publisher 403). Its content,
  that HR implies nonexistence in $H(19,6)$, is confirmed by the citation in arXiv:2403.10992v2, and Claim 1 re-proves it.
- S. W. Golomb, E. C. Posner, "Rook domains, Latin squares, affine planes, and error-distributing codes,"
  *IEEE Trans. Inf. Theory* 10(3):196–208, 1964.
- H. W. Lenstra Jr., "Two theorems on perfect codes," 1972 (no perfect group codes over non-prime-power alphabets).
- M. Cazorla García, arXiv:2405.03347 (2024), radius two only. M. A. Bennett, arXiv:2607.27555 (2026),
  radius two only. Neither treats radius one; Cazorla García notes that results for $e=1$ are "almost
  non-existent".
- D. B. Chandler, P. Sin, Q. Xiang, "The Smith group of the hypercube graph." This covers the adjacency
  matrix $A$ only, not $A-\theta_xI$, and makes no connection to perfect codes.
- Novelty check: I searched for Heden–Roos together with "1+(q-1)n divides", for Smith normal forms of
  Hamming graphs together with perfect codes, for "H(11,10)" and "(11,10^9,3)", and for MDS codes of
  distance 3 and length $q+1$. I also read the abstracts of arXiv:2403.10992, 2405.03347, 2604.03784
  and 2607.27555. I found no local-global reduction, no "HR equals the integral relaxation" statement,
  and no exclusion of $H(11,10)$. I make no priority claim beyond that search.
