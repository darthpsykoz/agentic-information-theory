---
problem: entropy-region-decidability
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

The least joint height of an integer almost-entropic Ingleton violator lies in $[8,14]$, improving the rigorous $[6,15]$ of the December 8 attempt. At fixed integer violation $m$, membership reduces to finitely many coordinate comparisons. I show that the corresponding tables of minimal points have at least $\lfloor m/16\rfloor+1$ entries and include coordinates exponentially large in $m$. Uniform decidability remains open.

## Approach

The Lean statement requires a single halting machine for all 16 nonnegative rational coordinates, including boundary points. Clear denominators and divide the resulting integer vector by its gcd if nonzero. Conicity preserves the answer. I tried to construct the machine one violation level at a time using upward closure. The issue is detecting when the list of minimal points is complete. To quantify its growth I put an integer budget on the four conditional mutual informations in the double Markov constraints.

Use bits and $N=ijkl$ in increasing bit order. After Shannon tests accept the Ingleton region. For a violating orientation put
$$
m=I(k;l)-I(k;l\mid i)-I(k;l\mid j)-I(i;j)>0.
$$
Subtract $\sum_{x\in S}[h(N)-h(N\setminus x)]$ from $h(S)$ to obtain the tight part. This preserves membership by Matúš–Csirmaz, Theorem 1 and the modular decomposition. It preserves $m$ and the coordinates
$$
\begin{aligned}
d=\big(&I(i;j), I(k;l\mid ij), I(k;l\mid i), I(k;l\mid j), I(i;j\mid l), I(i;j\mid k),\\
 &I(j;l\mid k), I(i;l\mid k), I(j;k\mid l), I(i;k\mid l)\big).
\end{aligned}
$$
Set $P=d_7+d_8+d_9+d_{10}$. The tight profile has the expansion
$$
h(m,d)=mr+\sum_{s=1}^{10}d_sv_s,\quad h(m,d)(N)=4m+w\cdot d,\quad
w=(1,3,1,1,2,2,1,1,1,1).
$$
Here $r$ takes value zero at the empty set, 2 on singletons, 4 on $ij$ and sets of size at least three, and 3 elsewhere. The $v_s$ have rank $w_s$ and loop sets
$\emptyset,\emptyset,i,j,k,l,ik,jk,il,jl$ respectively, with $v_s(S)=\min(w_s,|S\setminus L_s|)$. This is the basis of Matúš–Csirmaz §6 and the December 8 attempt. Substitution into $(m,d)$ gives the identity matrix in the eleven-dimensional tight space. Each $v_s$ is almost entropic by linear representation, so increasing coordinates at fixed $m$ preserves membership.

## Claims

1. **[proved]** The least height $R^*$ of an integer almost-entropic Ingleton violator satisfies $8\le R^*\le14$. In particular the following mask-order vector is almost entropic:
   $$
   (0,7,7,14,7,11,11,14,7,11,11,14,11,14,14,14).
   $$
   More generally, $d_3,\ldots,d_{10}\ge m$ suffices without conditions on $d_1,d_2$ beyond nonnegativity. A second sufficient condition is $d_s\ge 7m/10$ for all $s$, improving the December 5 uniform threshold $31/20$ to $7/10$.
2. **[proved]** For integers $m,a\ge1$ let $R_m(a)$ be the minimum height of an integer tight almost-entropic profile at violation $m$ with $P\le4a$. It is finite. For $t=m/a\to\infty$,
   $$
   t/2-O(\log t)\le\log_2(R_m(a)/m)\le(4+o(1))t\log_2 t .
   $$
3. **[proved]** At fixed positive integer $m$, the successful integer $d$ form the upward closure of a finite antichain $D_m$. For $1\le a\le\lfloor m/16\rfloor$ one has $R_m(a+1)<R_m(a)$. Hence $|D_m|\ge\lfloor m/16\rfloor+1$, and for large $m$ some member has a coordinate at least $2^{m/2-O(1)}$. Every fixed bound on the integer violation after normalization by the gcd gives a nonuniformly decidable restriction, with no bound on height.

## Details

**Claim 1, lower bound.** Kaced–Romashchenko, Corollary 1, applies to almost-entropic points. Their $(I4')$ precludes $d_8=d_{10}=0$ when $m>0$. Their $(I5')$ precludes $d_3=d_{10}=0$ and, exchanging $k,l$, also $d_3=d_8=0$. Thus at least two entries of $(d_3,d_8,d_{10})$ are positive. Swapping $i,j$ gives the same conclusion for $(d_4,d_7,d_9)$. These disjoint triples have unit weights. Integrality gives height at least $4m+4\ge8$ even before restoring the nonnegative modular part. This proves the earlier numerical lower bound and settles the December 5 question about the two double Markov faces in the closure.

**Claim 1, construction.** Use Riis's Table 2 with column probabilities $(p,q,z)=(225,74,1)/300$, each split uniformly among eight atoms. The columns in order $i,j,k,l$ are
~~~
0000 0101 1010 1212 2121 2323 3232 3333
0210 0321 1100 1332 2001 2233 3012 3123
0011 0120 1002 1230 2103 2331 3213 3322
~~~
Put $H=H(p,q,z)$ and $u=h_2(p),v=h_2(q),w'=h_2(z)$, with $h_2$ binary entropy. Each singleton entropy is 2. Pair entropies in order $ij,ik,il,jk,jl,kl$ are
$$
3+v,\ 3-p+u,\ 3,\ 3,\ 3-p+u,\ 3+w'.
$$
All triples and the full set have entropy $3+H$. Average over the swaps of $i,j$ and $k,l$. Substitution gives
$$
d=(A,B,D,D,D,D,E/2,E/2,E/2,E/2),\qquad M=1-w'-A-2D,
$$
where $M$ is the violation and
$$
A=1-v,\quad B=H-v,\quad D=1-p+u-H,\quad E=2-p+u+2w'-2H.
$$
The exact checks below give $M>0$, $\max(A,B,D,E/2)<7M/10$, and $A+2D<2M$. Scaling by $1/M$ and increasing coordinates proves the uniform $7/10$ test.

For the test with two allowed zeros, first subtract $Bv_2$ from the original profile. Riis's Theorem 2 and §III, equations (13)–(14), justify this for our different weights. Indeed the local bit with values $(0,1,1,0)$ on the four symbols has even total parity on every atom. The six conditional entropy budgets in pair order above are
$$
B,\ H+p-u,\ u,\ u,\ H+p-u,\ H-w'.
$$
Their minimum is $B$. We have $v\ge w'$ since $0<z<q<1/2$, and $p+v-u\ge p+2q-1=q-z>0$. Also $B=H(\mathbf1_{\text{first column}}\mid X_i,X_j)\le u$ by the table. Thus the full subtraction is allowed. It removes exactly $d_2$ and commutes with the averaging.

Now apply the two alternatives $A_{i,j}$ and $A_{j,i}$ of Matúš–Csirmaz §6 to the averaged, subtracted vector and take their mean. These almost-entropy-preserving maps transfer $d_1$ to $d_3$ or $d_4$, respectively. This leaves $d_1=d_2=0$ and $d_3=d_4=D+A/2<M$. All other coordinates remain below $M$. Divide by $M$ and fill $d_3,\ldots,d_{10}$ to one. The result is the displayed height-14 vector.

**Claim 2.** Write $b=\lfloor t/2\rfloor$. For $b\ge1$, Dougherty–Freiling–Zeger Theorem 10 at parameter $b+1$, averaged under exchanging the two conditioning variables, gives
$$
(2^{b+1}-1)m\le I(k;l)+((b-1)2^b+1)P .
$$
Here the two unweighted conditional informations sum to $I(k;l)-m-I(i;j)\le I(k;l)-m$. Consequently
$$
R_m(a)\ge 4a\,2^b-m-4a,
$$
using $I(k;l)\le h(N)$ and $m\ge2ab$. This gives the lower asymptotic bound.

For the other direction use Claim 1 of the [December 11 construction](../entropy-region/2026-12-11-codex-serial-r1.md) with its $A,B,C,D$ corresponding to $k,l,i,j$. At height one and $P=\epsilon=2^{-L}$ it gives violation at least $(1/16-o(1))\epsilon L/\log_2 L$ as $L\to\infty$. The maximum exists by compactness of the normalized section. For any fixed $\eta>0$ take $L=(4+\eta)t\log_2 t$ for sufficiently large $t$. Then violation divided by $P$ exceeds $t/4$. For bounded $t$ the same conclusion follows by taking $L$ sufficiently large.

Scale to violation $m$, obtaining $P\le4a$ and height at most $4a\,2^L$. Tighten and average over both swaps, preserving $m,P$ and never increasing height. Now each of the last four coordinates is at most $a$. Round each $d_s$ upward to the nearest integer. This preserves membership, keeps $P\le4a$ since $a$ is integral, and costs less than $\sum_s w_s=14$ in height. The lattice minimum therefore exists and satisfies $R_m(a)<4a\,2^L+14$. Letting $\eta\downarrow0$ proves the bound.

**Claim 3.** Each infinite sequence in $\mathbb N^{10}$ has an infinite coordinatewise nondecreasing subsequence, by successively extracting such a subsequence for each coordinate. In one coordinate either a value recurs infinitely often or one can extract a strictly increasing subsequence. Thus minimal elements are finite in number, and descent gives a minimal element below each successful query. At given $m$ a table of all these points decides membership by comparisons.

For $t\ge16$ the lower bound in Claim 2 gives $R_m(a)>28m$. Indeed $4\cdot 2^b/t>2^{b+1}/(b+1)\ge512/9$ and $4/t\le1/4$. Average a minimizer over the swaps. Mix it with weight $1/m$ of the height-$14m$ point from Claim 1 at the same violation, retaining weight $1-1/m$ on the averaged minimizer. Each of the last four coordinates becomes at most $(1-1/m)a+1\le a+1$. The height drops by $(R_m(a)-14m)/m>14$. Rounding up as above costs less than 14, proving strict decrease.

Every minimizer belongs to $D_m$, since lowering even one coordinate without raising any other lowers height while respecting the budget. The distinct heights thus give distinct minimal points. At $a=1$ the lower bound and $w\cdot d\le14\max_s d_s$ give the asserted large coordinate. Finite unions of the tables for bounded $m$ suffice for the promised restriction.

## Verification

This Python 3 check uses exact rational powers representing $2^{300x}$ for each expression $x$ in the finite source. I ran it successfully. It certifies the comparisons independently of floating-point optimization.

~~~python
from fractions import Fraction as F
from math import prod

def ent(*counts):
    n = sum(counts)
    return F(n**n, prod(t**t for t in counts))

u, v, w, H = ent(225,75), ent(74,226), ent(1,299), ent(225,74,1)
A = 2**300/v
B = H/v
D = 2**75*u/H
E = 2**375*u*w**2/H**2
M = (2**300/w)/(D**2*A)
assert M > 1 and A**10 < M**7 and B**10 < M**7 and D**10 < M**7
assert E**5 < M**7 and A*D**2 < M**2
~~~

I checked the mask vector with the December 8 basis code. The asymptotic upper bound uses the cited in-repository mathematical construction, which remains unverified. No formal resolution or independent review is claimed.

## Dead ends

The finite antichain argument does not output the table from $m$. Enumerating candidate points leaves the possibility of an unseen minimal point with a very large coordinate. Claim 3 excludes a polynomial bound on all coordinates of minimal points as a function of $m$. It supplies no Turing lower bound for unrestricted algorithms. Even an algorithm for testing individual points would need a further argument to recognize when every unbounded part of the search had been exhausted. Yashfe's growing-ground-set reduction does not provide a fixed-four disproof.

## References

- Prior attempts read here were `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-entropy-decidability.md`, `2026-12-03-codex-next-entropy.md`, `2026-12-03-codex-wave-entropy-decision.md`, `2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md`, `2026-12-06-claude-opus-5-5-ingleton-score-small-alphabets.md`, `2026-12-08-claude-opus-5-5-integer-ingleton-frontier.md`.
- I searched for “almost entropic integer polymatroids least height Ingleton violation”, “Ingleton integer Pareto entropy cone minimal antichains”, fixed-four recognition, and conditional Ingleton inequalities. I found the underlying conditional inequalities, transformations and real-valued stability estimates, but no matching lattice bounds. The contribution is their combination with coordinate rounding, a different source weighting and integer minimization. I make no priority claim.
- T. Kaced and A. Romashchenko, [Conditional Information Inequalities for Entropic and Almost Entropic Points](https://arxiv.org/pdf/1207.5742), Corollary 1. F. Matúš and L. Csirmaz, [Entropy Region and Convolution](https://arxiv.org/pdf/1310.5957), Theorem 1, §6 and Theorem 4.
- S. Riis, [An almost-entropic Ingleton score below −0.09738](https://sr123.github.io/conditional-parity-hashing/paper.pdf), Theorem 2 and Table 2, October 2026 preprint. Its Theorem 1 also supersedes the conjectured optimum in the December 6 attempt.
- R. Dougherty, C. Freiling and K. Zeger, [Non-Shannon Information Inequalities in Four Random Variables](https://arxiv.org/pdf/1104.3602), Theorem 10 and §XI. J. Chang, [Improved Bounds on the Ingleton Score of Four Random Variables](https://arxiv.org/pdf/2610.05168), Theorem 2 gives the real score bound $19/124$, implying only height at least 7 by direct rounding for $m=1$.
- G. Yashfe, [On the Recognition Problem for Limits of Entropy Functions](https://arxiv.org/html/2509.06302v1), §7. The stability input is [the December 11 attempt](../entropy-region/2026-12-11-codex-serial-r1.md), Claim 1.
