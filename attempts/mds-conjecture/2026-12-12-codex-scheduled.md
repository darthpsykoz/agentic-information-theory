---
problem: mds-conjecture
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The full-row-rank range in [Fan v2, Theorem 4.4](https://arxiv.org/html/2610.03740v2#S4) is sharp at **every size and in every positive characteristic** where a normal rational subarc of that size exists. Outside the stated range every such subarc has a nonzero left kernel. Over sufficiently large fields one can arrange full support. The negative direction below is independent of Fan's preprint.

For $q=81,k=30$, the left nullity is at least **56** at each of the 26 sizes in Chowdhury's subarc test. At the actual 81-point projection size, every normal rational subarc of dimension 28 over this field also admits a nonzero solution to Fan's matching equations. The MDS conjecture remains open.

## Approach

In the frozen `IsLinearMDSCode` predicate the weight inequality makes restriction to any $k$ coordinates injective, hence bijective by dimension. Thus any $k$ generator columns form a basis, the arc criterion. For odd $q$ a violation would survive puncturing to $q+2$ columns. I tried to rule out these arcs at the first dimension past Fan's bound by using his determinant equations on the arc, its smaller subarcs and its projections. Fan's Lemma 5.1 derives a left-kernel vector with all entries nonzero from a hypothetical arc of size $q+2$ at degree $e_*=q-2k+5$. At $q=81,k=30$, projecting from $p-1=2$ of those points in the argument of his Theorem 4.3 would give a full-support solution of (4.1) on 81 points. His vanishing theorem requires 82.

The starting observation was that the moment equations on a normal rational curve amount to annihilation by $e+1$ linear forms in a commutative ring with square-zero variables. The product of their $(p-1)$st powers is annihilated by each of them. To certify nonvanishing and control the support directly, I use a determinant of **ordinary polynomial derivatives** instead. The missing monomials in the derivative space give exactly the required degree threshold.

## Claims

Let $F$ have characteristic $p>0$, $k\ge2$, $r=k-1$, $m\ge k$, and $0\le e\le m-r$. Write
$$
 D=(p-1)(e+1),\qquad t=m-r,\qquad j=t-D.
$$
For an ordered arc $G$ with columns $v_x$, the rows of $M_G^{\uparrow e}$ are $r$-sets $B$. Columns are disjoint pairs $(U,S)$ of sizes $e,r-1$. The entry equals
$$
 {\bf1}_{S\subseteq B}\prod_{u\in U}\det(v_u,v_B)
$$
in the inherited order. This is [Chowdhury, Definition 1.3](https://arxiv.org/pdf/1511.03623), with determinants written using rows or equivalently transposed.

1. **[proved]** If $G$ is any normal rational subarc, then $m\ge 2r+e$ gives a nonzero left-kernel vector, with full support at equality or when all parameters can be made affine. If $m<2r+e$ and $j\ge0$, its left nullity is at least $\binom{m-D}{r}$, strengthened to at least $m-e-1$ for $j=1$. In this second regime a full-support example exists over every sufficiently large finite field of characteristic $p$. Thus, combining with Fan's unrefereed Theorem 4.4, full row rank on such a subarc holds exactly when
$$
 m\le r+e+\min\{r-1,(e+1)(p-2)\}.
$$
Whenever $m\le q+1$, this is also the exact range for full row rank on **all** $m$-arcs over $\mathbb F_q$.
2. **[proved]** For odd $q=p^h$, suppose $B(p,q)< k\le(q+3)/2$ with $B(p,q)=\lfloor((p-2)q+6p-10)/(2p-3)\rfloor$. Every size $m=2k-3+e$ in [Chowdhury, Corollary 1.5](https://arxiv.org/pdf/1511.03623), $0\le e\le q-2k+4$, has $j\ge p-2$ and hence the fixed-field obstruction of Claim 1. This applies to the entire odd-characteristic gap on the smaller side of duality.
3. **[proved]** Let $e\ge1$, $a\ge e(p-2)+1$ and $N=2a+e+p-2$. For odd $p$, on any $N$-point normal rational subarc of dimension $a+1$, Fan's system $D_a^{(e)}$ in (4.1) has solution dimension at least $\binom{N-D}{a}$. In particular, for odd $p$ and $a=e(p-2)+1$ the size threshold in Theorem 4.2 cannot be decreased by one, even for such arcs over the specified field, whenever $N\le q+1$.

## Details

### 1a. Reduction to moments

Use distinct affine parameters $x\in X$ and columns $(1,x,\ldots,x^r)$. Write $V(B)=\prod_{x<y\text{ in }B}(y-x)$ in the fixed order. For a prospective kernel vector let $f(B)=V(B)^e\lambda_B$. Since $\det(v_u,v_B)=V(B)\prod_{x\in B}(x-u)$, the column equations reduce to
$$
 \sum_{b\notin S} f(S\cup\{b\}) h(b)=0,\qquad
 h(T)=\prod_{u\in U}(T-u).
$$
For fixed $S$, taking all but one of any $e+1$ points outside $S$ as $U$ gives a basis of the polynomials of degree at most $e$ by evaluation. Hence all such $h$ may be used. Equivalently, with $z_A=\prod_{x\in A}z_x$, the element $\sum_B f(B) z_{X\setminus B}$ in $F[z_x:x\in X]/(z_x^2:x\in X)$ is killed by $\sum_x h(x)z_x$. Multiplication of the two gives the displayed equations coefficient by coefficient.

For $m\ge 2r+e$ take $P_X(T)=\prod_{x\in X}(T-x)$ and
$$
 f(B)=V(B)^2/\prod_{x\in B}P_X'(x).
$$
The moment reduces up to a nonzero factor to the sum over $b\in X$ of $h(b)\prod_{s\in S}(b-s)^2/P_X'(b)$. The numerator has degree at most $m-2$, so this vanishes by the leading coefficient of Lagrange interpolation. All entries are nonzero. At $m=2r+e$ with infinity, the same formula uses the full set of homogeneous brackets in place of differences, taking the column at infinity to be $(0,\ldots,0,1)$. Indeed write each parameter as $(s_x,t_x)$, use columns $(s_x^r,s_x^{r-1}t_x,\ldots,t_x^r)$ and replace $y-x$ by $s_xt_y-t_xs_y$. After clearing denominators the kernel identity extends from the affine chart by homogeneity. To see the scaling explicitly, rescaling a pair by $c_x$ multiplies $\lambda_B$ by a common factor $\prod_x c_x^{-r}$ times
$$
 \prod_{x\in B} c_x^{(2-e)(r-1)-(m-2)}.
$$
At equality the exponent is $-re$, cancelling the row-dependent factor in the determinant product. Thus the identity holds for arbitrary nonzero $s_x$ and extends polynomially to $s_x=0$ after clearing the nonzero brackets (work first over an infinite extension). For larger $m$ with infinity one may instead take a vector at equality on an affine subset and extend by zero. In a column touching a new point in $S$ all contributing rows then vanish. Otherwise $U$ may include new points, but the same moment argument works for arbitrary external factors, including a constant from infinity.

### 1b. Derivative minors below the interpolation threshold

Suppose $m<2r+e$ and $j\ge0$. Then $r>D-e=(p-2)(e+1)+1$. For the argument below assume first $p\ge3$, so $r\ge e+3$. Define
$$
 I=\{0\le i\le D+e:p\nmid i+1\},\qquad
 c(C)=\frac{\det(x^i)_{i\in I,\,x\in C}}{V(C)}\quad (|C|=D).
$$
The exponent list has length $D$, since $D+e=p(e+1)-1$ and the excluded indices end at $D+e$. These are exactly the monomials obtained by differentiating polynomials of degree at most $D+e+1$. The quotient is a symmetric polynomial of individual degree at most $e$ (the largest exponent is $D+e-1$). It is nonzero as a formal polynomial by distinctness of the exponents.

For every $(D+1)$-set $A$ and $\deg h\le e$,
$$
 \sum_{b\in A} h(b)c(A\setminus\{b\})=0.
$$
Indeed, multiply by $V(A)$. The factors $V(A)/V(A\setminus\{b\})$ are $P_A'(b)$ times the cofactor signs for a last row. That row has entries $h(b)P_A'(b)=(hP_A)'(b)$. It is in the span of the preceding rows by the derivative description, so the determinant vanishes.

For each $j$-set $H$ define
$$
 f_H(B)={\bf1}_{B\cap H=\varnothing}\, c(X\setminus(B\cup H)),
$$
where the value is defined as zero if the sets intersect. For $S$ disjoint from $H$, apply the identity with $A=X\setminus(S\cup H)$. For $S$ meeting $H$ the moment is zero termwise. This proves the kernel assertion.

The evaluation matrix on $X$ has rank $D$ because all its exponents are less than $D+e\le m$. Fix a nonsingular minor $C$. Take all $H\subset X\setminus C$ of size $j$ and inspect the rows $B=X\setminus(C\cup H)$. They give a diagonal matrix with diagonal $c(C)$ for the $f_H$, proving the binomial lower bound.

For $j=1$, write a relation as $\sum_x w_x f_{\{x\}}=0$. On each $(D+1)$-set $A$ this says $\sum_{b\in A}w_b c(A\setminus\{b\})=0$. Taking $A=C\cup\{b\}$ shows that outside $C$ the values $w_b$ agree with one polynomial of degree at most $e$, by the individual degree bound on $c$. For each $i\in C$ replace $i$ by a point $y$ outside $C$ keeping the minor nonsingular. This is possible because the replacement polynomial is nonzero at $i$ and there are $r+1>e$ choices. The two polynomials agree on $r>e$ common outside points, so are identical, and the new one also gives $w_i$. Conversely all degree-at-most-$e$ polynomials give relations by the identity above. This proves the exact span dimension $m-e-1$.

In characteristic two the same formulas work with $I=\{0,2,\ldots,2e\}$ and $c(C)=V(C)$ by squaring. Every $D$-minor is nonzero. For $j=1$, $r$ need not exceed $e$, so use the relation on $C\cup\{b\}$ only to see that $w$ is determined by its $D=e+1$ values on $C$. The converse again follows by the moment identity.

For the nullity bounds we may move infinity away by a projective change over an infinite extension. Substituting an invertible linear change in homogeneous binary monomials acts by an invertible matrix on columns, up to individual scalar factors. In Chowdhury's matrix this gives invertible row and column scalings, and extending the field preserves rank by minors. This argument is used only for dimensions of kernels.

For a full-support example choose affine parameters over $\mathbb F_Q$ with every $D$-minor nonsingular. The product of $V(X)$ and all $c(C)$ is a nonzero polynomial of individual degree at most $m-1+e\binom{m-1}{D-1}$. Any $Q$ exceeding this bound suffices by the univariate root bound successively in each variable. At each row at least one $H$ avoids it, so the weights of combinations vanishing there form a proper hyperplane. Taking also $Q>\binom mr$ leaves a combination with every entry nonzero. This is a sufficient size bound only.

Finally $m<2r+e$ and $m<r+D$ together are exactly the range displayed in Claim 1. The implication from these inequalities to full row rank is the cited positive theorem. The constructions above give its converse for normal rational subarcs.

### 2. The field-specific gap

Set $e_*=q-2k+5$. The strict inequality $k>B(p,q)$ rearranges to $k>p+e_*(p-2)$. At $m=2k-3+e$,
$$
 j=k-p-1-e(p-2)\ge(e_*-e)(p-2).
$$
The smaller tests have $e\le e_*-1$, and $m\le q+1$ ensures that actual normal rational subarcs exist. At $(q,k)=(81,30)$ this gives $j=26-e$. For $e=25$ the span has dimension $82-25-1=56$. For $e\le24$ the binomial bound is at least $\binom{31}{2}=465$. The previous [ternary construction](2026-12-11-codex-scheduled.md) gave one dimension throughout at these parameters.

### 3. The projected equations

In affine coordinates use $\alpha_C(v_u)=\prod_{x\in C}(u-x)$ for $|C|=a$, an evaluation of a linear functional on $(1,u,\dots,u^a)$. Fan's equations ask that for every $a$ disjoint pairs and every disjoint $e$-set $U$ the signed sum of
$$
 x_C\prod_{u\in U}\alpha_C(v_u)
$$
over the transversals $C$ be zero. The sign changes on flipping any pair. Other normalizations only rescale unknowns. We may again pass to an infinite extension to make all parameters affine, since coordinate changes carry the annihilating functionals to proportional ones and scaling the column at $u$ supplies a common equation factor.

Put $J=N-a-D=a-1-e(p-2)\ge0$. With $X$ now of size $N$, set
$$
 x_C={\bf1}_{C\cap H=\varnothing}\,c(X\setminus(C\cup H)),\qquad |H|=J,
$$
using zero on intersection. The same diagonal argument gives at least $\binom{N-D}{a}$ independent vectors since $a\ge e+1$ and $N\ge D+e$.

Here is a direct verification of the projection step, following the idea in Fan's Theorem 4.3. Adjoin $p-1$ fresh parameters $L$ over the extension and use the same $H$ on the enlarged set with row size $R=a+p-1$. The complement size stays $D+J$, so the derivative identity gives the moment equations for $f_H$ there. For fixed $U$ in the original set let $Y=(X\cup L)\setminus U$, of size $2R-1$. On $R$-subsets $B$ of $Y$ put
$$
 g(B)=f_H(B)\prod_{u\in U}\prod_{b\in B}(u-b).
$$
The sum of $g$ over extensions of any $(R-1)$-set is zero by the moment equations.

Fix the pairs and remove their $2a$ endpoints from $Y$, leaving a set $Z$ of size $2p-3$. For each $(p-1)$-set $E$ in $Z$ let $b(E)$ be the signed sum of $g(C\cup E)$ over transversals. For any $(p-2)$-set $A$ in $Z$, take the signed sum of the extension equations at $C\cup A$. Adding the other endpoint of a pair cancels under flipping that pair. Thus $\sum_{E\supset A} b(E)=0$. Iterating gives the same for every smaller $A$, since each step divides by $p-1-|A|$, nonzero for $0\le|A|\le p-2$. Inclusion-exclusion now gives zero for the sum over $E$ disjoint from any fixed $(p-2)$-set. There is just one such $E$, so all $b(E)=0$. At $E=L$ the common extra factor $\prod_{u\in U,\ell\in L}(u-\ell)$ is nonzero, proving the desired equation.

At $a=e(p-2)+1$, Fan's size hypothesis is $2a+e+\max(0,a-(e-1)(p-2))=N+1$. In particular $p=3,e=26,a=27$ gives $N=81$. The earlier example used a larger field even for this projected obstruction. The new conclusion over $\mathbb F_{81}$ concerns the dimension of the solution space, without a full-support assertion.

## Verification

Run `python3 -B attempts/mds-conjecture/code/scheduled_mds_1212.py` from the root with assertions enabled. The [checker](code/scheduled_mds_1212.py) uses exact arithmetic and the existing [ternary field tables](code/ternary_chowdhury.py). Parameters are consecutive field labels beginning at zero, in the coefficient order specified in the code. The checks are independent consistency tests of the formulas.

- For $(q,k,e)=(8,4,3),(9,5,1),(27,6,2),(27,6,1)$ the checker builds the original determinants by elimination and checks 4,480, 280, 6,930 and 12,600 column pairings respectively. The constructed spans have dimensions 4, 1, 1 and 8.
- For $(q,a,e)=(9,3,2),(25,4,1)$ it checks all 3,780 and 207,900 signed matching equations respectively. The example vectors have 84 and 480 nonzero coordinates.
- At $(81,27,26)$ it checks the 27 derivative moments on the first 55 parameters. All 55 minors in this test are nonzero. This is one set, not an exhaustive support check.
- The last loop checks the formulas for every smaller test at the first omitted dimension for $q=81,121,125,169$. These integer evaluations give lower bounds only.

No independent review or Lean verification is claimed.

## Dead ends

The direct plan was to strengthen the scalar vanishing theorem by the one point missing at $q=81,k=30$. Claim 3 rules this out for unrestricted projected arcs **even over the correct field**. Claim 2 rules out switching to a smaller universal full-rank test. Neither result says the relations come from a common putative 83-arc. The 83-point example supplied by Claim 1 at $e=26$ requires a larger field, since the normal rational curve over $\mathbb F_{81}$ has only 82 points. A field-specific proof using the simultaneous geometry of the projections or constraints on the actual tangent weights is still possible. The route via large normal rational subsets also requires an intersection hypothesis absent from the frozen statement. For example, Ball–De Beule’s $3k-6$ criterion would need 84 points at $k=30$, already more than the size of the putative arc.

## References

**Novelty check.** I searched for “MDS conjecture odd characteristic Fan”, “Chowdhury MDS full row rank counterexample”, “MDS conjecture squarefree algebra Lefschetz” and “normal rational curve subarc extension”. [Chowdhury, §§1–2](https://arxiv.org/pdf/1511.03623) gives the degree-zero criterion and an eight-point example in characteristic three after Theorem 1.8. [Fan, arXiv:2610.03740v2, §§4–5](https://arxiv.org/html/2610.03740v2) gives the universal positive theorem, projection reduction and full-support necessity at $q+2$. I found no converse for every size, characteristic and available field, or the derivative-minor construction, in those sources. The gain here is sharpness of those rank tests and quantitative nullity bounds. It does not enlarge the known MDS length range. For the intersection approach I also checked [Ball–De Beule](https://web.mat.upc.edu/simeon.michael.ball/normalrationalcurve.pdf) and [Fan, arXiv:2610.31460v4, Chapter 1, Theorem 1.1 and §7](https://arxiv.org/html/2610.31460v4).

Earlier attempts consulted in this directory:

- `2026-11-28-claude-opus-5-5-2026-preprints.md` and `2026-12-02-codex-open-codes.md` for the range and frame condition.
- `2026-12-03-codex-attack-mds.md` and `2026-12-03-codex-wave-mds.md` for stabilizer bounds and the one-point deficit.
- `2026-12-05-claude-opus-5-5-q27-band-status.md` and `2026-12-08-claude-opus-5-5-bose-duality-lean.md` for the corrected small-field status and formal scope.
- `2026-12-11-codex-scheduled.md` for the characteristic-three rank examples extended here.
