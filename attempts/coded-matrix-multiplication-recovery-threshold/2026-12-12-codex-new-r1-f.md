---
problem: coded-matrix-multiplication-recovery-threshold
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain $K^*(2,2,2)=9$ over every infinite field by excluding eight replies for $N\ge127$. I also give a finite test for general partitions over algebraically closed fields. The value for $(3,3,3)$ remains open here.

## Approach

Eight replies leave at most four dimensions for products decoding to zero. Varying the inner basis forces two off-diagonal factors to share a projective coordinate $t$. The other interference terms then force a degree bound in $t$ incompatible with decoding.

## Claims

1. **[proved]** For $(2,2,2)$ over any field, no scheme with $N\ge127$ recovers from every eight workers. Thus the universal threshold over an infinite field is nine.
2. **[proved]** Over an algebraically closed field put $r=p_1p_2$, $s=p_2p_3$, $\Delta=\binom{r+s-2}{r-1}$. Then $K^*\le k$ iff recovery from every $k$ workers is possible at $N=(k-1)\Delta+1$.

## Details

**Proof of claim 1.** Suppose any eight suffice. Write $\alpha,\beta$ as coefficient matrices whose entries are vectors indexed by workers. Products of vectors are coordinatewise. On any restriction to at least eight workers the span $W$ of the sixteen products admits a linear decoder
$$
L(\alpha_{iv}\beta_{wj})=\delta_{vw}E_{ij}
$$
to the space of $2\times2$ matrices, using any eight workers there. Compare coefficients by testing one pair of blocks at a time with nonzero block product. Equivalently the four target bilinear forms lie in the span of any eight worker forms.

We have $\dim W\le8$ by equality of row and column rank. Indeed among nine independent worker forms the spans obtained by omitting one have zero common intersection. Thus $H=\ker L$ has dimension at most four. Any nontrivial linear combination of the four $\alpha$ entries vanishes on at most seven workers, since otherwise a nonzero scalar input matrix would be invisible there even when multiplied by the identity. Likewise for $\beta$.

Extend scalars to the algebraic closure, preserving the decoding identities. Invertible changes $(\alpha,\beta)\mapsto(U\alpha R,R^{-1}\beta V)$ preserve them by composing $L$ with $M\mapsto U^{-1}MV^{-1}$. Nonzero workerwise rescalings are harmless too.

For $x=(x_1,x_2)^T\ne0$ put $f=\alpha x$ and $g^T=(-x_2,x_1)\beta$. All four entries of $fg^T$ belong to $H$. If $\dim H=4$, their coordinate determinant is homogeneous of degree eight in $x$, hence has a projective zero, including the identically zero case. In smaller dimension dependence is automatic. Thus for some $x$ there is a nonzero constant matrix $M$ with $f^TMg=0$ at every worker. Rank one would cover all workers by two zero sets of size at most seven. Hence $M$ is invertible.

Choose $R$ with first column $x$ and second column pairing to one with $(-x_2,x_1)$, making this row the second row of $R^{-1}$. Discard at most fourteen workers where $f$ or $g$ vanishes. Now $g$ is proportional to $JM^Tf$ with $J(u,v)^T=(-v,u)^T$. Using $U,V$ and rescaling, make both vectors $(1,t)^T$ at each worker. A common first coordinate avoiding zero exists over the infinite extension since only finitely many lines are excluded. Each $t$ occurs at most seven times by the zero-set bound. Since $127-14>16\cdot7$, retain seventeen distinct values. We have
$$
\alpha=\begin{pmatrix}1&a\\t&b\end{pmatrix},\qquad
\beta=\begin{pmatrix}c&d\\1&t\end{pmatrix}.
$$

Recompute $W,H$ on these workers. Here and on every further restriction of size at least eight, $a,ta,b,tb$ are independent modulo $H$ since they decode to the four matrix units. Meanwhile $H$ contains
$$
1,t,t^2,\ ac,ad,bc,bd,\quad
u=c-a,\quad v=d-ta,\quad w=tc-b,\quad z=t(d-b).
$$
In particular
$$
tu=b-ta+w\notin H,\qquad t^2u-t(v+w)+z=0.
$$
If $H$ consisted just of polynomials of degree at most two, the second identity would force the quadratic coefficient of $u$ to vanish by comparing degree four, contradicting the first. Thus $\dim H=4$ on every such restriction.

On the seventeen points write $H=\langle1,t,t^2,h\rangle$. Substituting the expansions of $u,v+w,z$ into the identity gives $Q(t)h=P(t)$ with $\deg Q\le2,\deg P\le4$. The coefficients of $Q$ are the three signed $h$-coefficients of those vectors. If all vanished the same degree-four comparison would give $tu\in H$. Thus $Q\ne0$. For every $y\in H$ there is a polynomial $F_y$ of degree at most four evaluating to $Qy$, even at zeros of $Q$.

With indeterminate $T$ put
$$
D=F_v-TF_u,\qquad E=F_{ad}-TF_{ac}.
$$
Both have degree at most five and $E(t)=aD(t)$ since $v-tu=d-tc$. If $D=0$, removing at most two zeros of $Q$ gives $tu=v$ there, impossible by the restriction argument. Since $c=a+u$, the polynomial
$$
(QE)^2+F_u(QE)D-QF_{ac}D^2
$$
vanishes at all seventeen points, including zeros of $D$. Its degree is at most sixteen, so it vanishes identically. Thus $X=QE/D$ satisfies $X^2+F_u X=QF_{ac}$. A reduced denominator must divide the numerator squared, so $X$ is polynomial. Its degree is at most four since otherwise $X^2$ dominates both other terms.

Remove zeros of $QD$, leaving at least ten workers. Here $Qa=X$, $Qc=X+F_u$, and $Qb=tQc-F_w$ has degree at most five in $t$. Hence $QH$ together with $Qa,Qta,Qb,Qtb$ lies in the seven-dimensional space of evaluations of degree at most six. Yet these span dimension eight by the restriction argument and invertibility of scaling by $Q$. This contradiction proves the converse.

For achievability, index blocks from zero and encode $A_{iv}$ with exponent $2i+v$ and $B_{wj}$ with exponent $4j+1-w$ at distinct field points. The product has degree at most eight and its coefficients at $2i+4j+1$ give precisely the desired blocks. Any nine evaluations suffice.

**Proof of claim 2.** The same independent-worker argument bounds the span $S$ of worker forms by $k$ dimensions. Intersect $\mathbb P(S)$ with the Segre variety of rank-one forms in $\mathbb P^{rs-1}$. There are at most $\Delta$ irreducible components. Indeed the Segre degree is $\Delta$ by the leading coefficient of its Hilbert function $\binom{n+r-1}{r-1}\binom{n+s-1}{s-1}$ (all bidegree $(n,n)$ monomials occur). Successive hyperplane cuts cannot increase the sum of component degrees by Bézout, retaining contained components and dropping disjoint ones.

Assign each nonzero worker to a component containing it, and zero workers arbitrarily to any component. At least one nonzero worker exists. Some component receives at least $k$ workers, so its vector span contains the target space. If that span has dimension $d\le k$, choose arbitrarily many points on the component with every $d$ independent. At each step avoid the spans of all subsets of fewer than $d$ chosen representatives, a finite union of proper closed subsets on the irreducible component. For $d=1$ repetitions work. Factoring representatives gives schemes for every $N\ge k$. The converse follows by monotonicity in the number of replies.

## Verification

The catalog has lean_status pending. There is no frozen Lean statement to compare or certify against. This is a handwritten argument for the mathematical question as written. I rechecked the sign in $z=t(v+w)-t^2u$, the degree bounds $14,16,16$ before division, and the loss of at most seven distinct points afterwards. No step divides by two or assumes generic initial workers. No numerical evidence or independent verification is claimed.

## Dead ends

Excluding extensions of Strassen's seven products alone misses the eight-dimensional case. Wang and Duursma even achieve eight of nine over characteristic zero. The proof above uses the universal worker quantifier and does not locate the largest feasible $N$ for eight replies. For $(3,3,3)$ at $k=28$, the kernel budget is nineteen, so the nine products from an orthogonal inner pair need not be dependent by dimension. Claim 2 reduces the question over algebraically closed fields but does not evaluate that test.

## References

- No prior attempt files existed. Related [coded-computing-tensor-rank-straggler-frontier.md](../../hypotheses/coded-computing-tensor-rank-straggler-frontier.md) proposes the seven-reply obstruction and reports small-field checks. The argument here bypasses rank-seven classification.
- Searched for coded matrix multiplication recovery threshold lower bounds, Strassen parity checks, and 2025–2026 entangled polynomial code converses. I found no unrestricted eight-reply exclusion in the sources checked. No priority claim.
- Yu, Maddah-Ali and Avestimehr, [Straggler Mitigation](https://arxiv.org/pdf/1801.07487), arXiv Theorems 1 and 3 and Eq. (25), for the upper bound and rank sandwich. The converse above raises the catalog's lower bound from seven to nine for this partition.
- Wang and Duursma, [Parity-Checked Strassen Algorithm](https://arxiv.org/pdf/2011.15082), Proposition 3 and Eq. (9), for the finite-worker comparison.
- [Straggler- and Adversary-Tolerant Secure Distributed Matrix Multiplication](https://pmc.ncbi.nlm.nih.gov/articles/PMC9955190/), Proposition 6 and following comparison, provides a polynomial construction without an unrestricted converse.
- Soto, [Optimal Secure Coded Distributed Computation over all Fields](https://arxiv.org/pdf/2504.18038), 2025, Definition 1 and Sections II–IV, for designed product-code thresholds and algebraic geometry codes.
- [Intersections in Projective Space](https://www.therisingsea.org/notes/hartshorne1-7.pdf), Theorem 7.7, for the hyperplane degree bound.
