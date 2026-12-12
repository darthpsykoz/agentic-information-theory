---
problem: courtade-kumar-multibit-threshold
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain dimension-independent high-noise intervals for all two-bit quantizers and for nearly balanced three-bit quantizers. In both intervals the maximizers are exactly partitions into subcubes of the prescribed codimension. The threshold remains open.

## Approach

Mahdavifar and Beirami's fixed-quantizer expansion suggests controlling the first Fourier level of each cell. To make the noise interval uniform, I round near-extremal linear forms and compare noisy entropy directly with the resulting subcube. For three bits a supporting line cancels the first-order effect of cell-size imbalance in the Fang–Huang cosine estimate.

## Claims

Write $r=1-2p$ and $C=(\ln 2)(1-h_2(p))$. Use nats throughout. For a set $A$ let $a=\Pr(A)$, $F=1_A$, $T=T_r$ the BSC averaging operator and $J(A)=\mathbb E[TF\ln(TF/a)]$, zero for the empty set. Let $d(A)$ be the minimum uniform symmetric-difference distance to a subcube of codimension one or two.

1. **[proved]** For $0<r\le 1/64$, $J(A)\le C/2-r^2d(A)/2000$. Thus $I(f(X);Y)\le 2C$ for every two-bit quantizer, with equality exactly for partitions into four codimension-two subcubes.
2. **[proved]** For $0<r\le 1/512$ and $|a-1/8|\le 1/1024$, $J(A)\le (a+1/4)C$, with equality exactly for a codimension-three subcube. Hence $I(f(X);Y)\le 3C$ if all eight masses satisfy this condition, with equality exactly for partitions into eight such subcubes.

## Details

By reversibility $TF$ is the posterior cell probability, so mutual information is the sum of the cell scores. A codimension-$j$ subcube $B$ has mass $b=2^{-j}$ and score $bjC$ by independence. Four cells each of mass at least $1/4$ must all have mass $1/4$. These facts give the partition statements from the cell bounds.

**Common estimates.** Write $W=\sum_i(\mathbb E FX_i)^2$. The odd difference $G=F(x)-F(-x)$ has linear projection $L$ of squared norm $4W$, so $4W\le\mathbb E G^2\le2a$. For $a\ge1/10$ and $r\le1/64$,
$$
J(A)\le r^2 W/(2a)+6r^4. \tag{1}
$$
Indeed $Z=TF-a=U+V$ with $U=rL/2$ and $V$ of degrees at least two. Walsh multipliers $r^j$ and Bonami–Beckner ($\|T_{1/\sqrt3}h\|_4\le\|h\|_2$) give $\|V\|_2\le r^2\sqrt a$, $\|V\|_4\le3r^2\sqrt a$. The fourth moment of a linear form gives $\|U\|_4\le3^{1/4}r\sqrt{a/2}$, hence $\|Z\|_4\le r\sqrt a$. Since $\mathbb E U^3=0$, Hölder gives
$$
|\mathbb E Z^3|\le 3\|U\|_4^2\|V\|_2+3\|U\|_2\|V\|_4^2+\|V\|_4^3
\le 3r^4 a^{3/2}.
$$
Apply $(1+t)\ln(1+t)-t\le t^2/2-t^3/6+t^4/3$ at $t=Z/a$. This follows by integrating $t^2(1-s)/(1+st)$ over $0\le s\le1$ and using $1+st\ge1-s$ in the quadratic remainder of the reciprocal. The error coefficient is at most $1/2+1/(2\sqrt a)+1/(3a)<6$.

**Local comparison.** Let $B$ fix the first $j\in\{1,2,3\}$ signs positive after symmetries, $d=\Pr(A\triangle B)>0$, $H=F-1_B$, $P=TF$, $Q=T1_B$. Then
$$
J(A)-J(B)=\mathbb E[H\,T\ln(Q/b)]+aD(P/a\Vert Q/b),
$$
where $D$ uses densities relative to the uniform law. At a point violating $s$ fixed signs, $T\ln(Q/b)=jC-2sr\,\operatorname{atanh}r$, since $Q/b=\prod_{i\le j}(1+rx_i)$. As $C\ge r^2/2$ and $r\,\operatorname{atanh}r-C=-\ln(1-r^2)/2$, the linear term is at most $-r^2d/2$ for $j=1,2$, and at most $C(a-b)-r^2d$ for $j=3$.

Put $K=H-(a-b)1_B/b$. For $d\le b$, using $D\le\chi^2$ and $\mathbb E K=0$,
$$
\frac{aD(P/a\Vert Q/b)}{r^2d}
\le\frac{(d/a)(4j+2\ln(2/d))+4r^2/a}{(1-r)^j}.\tag{2}
$$
Indeed the divergence term is at most $\|TK\|_2^2/[a(1-r)^j]$ and $\|K\|_2\le\sqrt d+d/\sqrt b\le2\sqrt d$. Each fixed-coordinate coefficient is at most $2d$ in magnitude. The norm of the remaining linear coefficient vector is at most $d\sqrt{2\ln(2/d)}$ by testing against any unit linear form $S$ on the free signs. Jensen on the disagreement event and $\mathbb E e^{t|S|}\le2e^{t^2/2}$ give this bound on $\mathbb E|HS|$ after optimizing $t>0$.

For $a\ge1/10$, $r\le1/64$, (2) is below $0.44$ if $j\le2$ and $d\le0.018a$, and below $0.9$ if $j=3$ and $d\le0.03a$. Substitute the upper limit on $d$ by monotonicity and use $\ln(2/0.0018)<7.1$, $\ln(2/0.003)<6.6$. Both ranges imply $d\le b$.

**Proof of claim 1.** For $0<a<1/10$, $J(A)\le r^2a\ln(1/a)<0.231r^2$. Indeed for input uniform on $A$, sum the output entropy deficits one sign at a time, conditioning on past input signs instead of past outputs to upper bound each deficit by data processing. For conditional bias $t$ use $C(rt)\le r^2 C(t)$, writing $C(u)=\sum_{m\ge1}u^{2m}/[2m(2m-1)]$ for the capacity at correlation $u$. The input deficits sum to $\ln(1/a)$. The empty cell is immediate.

For $a\ge1/10$, if $1/2-W/a\ge0.004$, (1) gives a gap at least $(0.002-6/4096)r^2>r^2/2000$. Otherwise set
$$
e=2a-4W<0.016a,\qquad u=\Pr(A\cap(-A)).
$$
Then $\|G-L\|_2^2=e-2u$. Round each coefficient of $L$ to the nearest half-integer to form $R$. Since $G$ is integer-valued,
$$
1-2\pi^2e\le\mathbb E\cos(2\pi L)=\prod_i\cos(2\pi\widehat L_i)
\le\exp(-2\pi^2\|L-R\|_2^2).
$$
Here $|\cos t|\le e^{-\operatorname{dist}(t,\pi\mathbb Z)^2/2}$. The positive product forces an even number of nonintegral rounded coefficients. Also $\|L-R\|_2^2\le1.25e$ since $-\ln(1-x)\le1.25x$ for $0\le x\le0.32$ by convexity and the endpoint value.

Thus $\|R\|_2\le1+\sqrt{0.02}$ and $\|G-R\|_2^2\le2.25e-2u$ by orthogonality. Zero is excluded since $\|L\|_2^2=2a-e>1.25e$. Four half-unit coefficients would give $|R|=2$ with probability $1/8$, impossible since $|G|\le1$. The norm and parity leave only one unit coefficient or two half-units, up to signs. Consequently $B=\{R=1\}$ has codimension one or two. Since $F=1_{\{G=1\}}+1_{A\cap(-A)}$ and sign reversal exchanges the two nonzero levels,
$$
\Pr(A\triangle B)\le u+\tfrac12\|G-R\|_2^2\le1.125e\le0.018a.
$$
The local comparison now gives the claimed gap, including equality when $d=0$.

**Proof of claim 2.** Suppose $J(A)\ge(a+1/4)C$. Set $m_i=\mathbb E[X_i\mid A]$, $v=\sum m_i^2=W/a^2$. By (1),
$$
v\ge1+(1/4-12r^2)/a>2.983.
$$
Use Fang–Huang Lemma 2.3 with $S=\sum m_iX_i$, without normalizing its variance. Put $\theta_i=\pi|m_i|/2$, $P_0=\prod\cos\theta_i$, $Q_0=\prod\cos(2\theta_i)$ and $\Delta=1+Q_0-12P_0$. Symmetry and $\mathbb E F(S-2)=a(v-2)$ give
$$
16a(v-2)\le 8\mathbb E(|S|-2)_+\le v-1-\Delta/(3\pi).
$$
Thus, using $16a>1$,
$$
\Delta\le3\pi\left[\frac{(8a-1)^2}{4a}+\frac{(16a-1)12r^2}{a}\right]<0.006.
$$
To quantify rigidity, $12P_0\le12e^{-\pi^2v/8}<1/3$, so $Q_0<-0.65$. An odd number of $|m_i|$ exceed $1/2$. If only one did, $|Q_0|\le e^{-\pi^2(v-1)/2}$, impossible. Take three such indices and let $q$ be the geometric mean of their $-\cos(2\theta_i)$, so $q>0.86$. As in Fang–Huang Lemma 2.2, AM–GM gives
$$
P_0\le ((1-q)/2)^{3/2}\le (1-q^3)/18\le(1+Q_0)/18.
$$
The middle inequality follows by dividing by $1-q$ for $q<1$ and using $q>0.86$. Hence $0\le1+Q_0\le3\Delta<0.018$. In particular $v\le1+16a/(16a-1)<3.02$ by the preceding moment bound. The cosine product gives
$$
\sum_i\operatorname{dist}(|m_i|,\{0,1\})^2\le-2\ln(0.982)/\pi^2<0.004.
$$
Rounding therefore gives exactly three ones (the rounded vector has norm at most $\sqrt{3.02}+\sqrt{0.004}<2$). For those indices $J$, $\sum_{i\in J}(1-|m_i|)\le3-v+0.004<0.021$. Fix their preferred signs to obtain $B$. A union bound conditional on $A$ yields
$$
\Pr(A\triangle B)/a\le |a-1/8|/a+\sum_{i\in J}(1-|m_i|)<0.03.
$$
The local comparison is strict unless $A=B$, proving the assertion.

## Verification

First attempt, with no prior filenames in this directory. The problem is open with `lean_status: pending` and no paired frozen statement. I checked against the written question only. No Lean verification or numerical search. I rechecked the normalization of the odd difference, the overlap term, the sign of $1-16a$, and the equality cases. For example, reporting $X_1$ and then $X_2$ or $X_3$ according to $X_1$ attains equality without using a fixed pair.

## Dead ends

The scalar theorem cannot be iterated after arbitrary conditioning since a cell need not carry a product law. The stronger constant cell cap in claim 1 also fails globally. At $r=1$ a mass-$3/8$ cell has score $(3/8)\ln(8/3)>(\ln 2)/2$, so continuity gives failures inside the permitted interval. This does not produce a violating partition.

For seven bits, varying the four weight-two coset leaders in the length-11 shortened Hamming construction cannot improve its best leading coefficient. With zero and all singletons included, the four pairs form a simple graph of degrees $d_i$. The sum $\sum_i d_i^2=8+2\sum_i\binom{d_i}{2}\le20$ is maximized by a star. Thus $\sum_i(1-2(1+d_i)/16)^2\le 7-1/64$, as in the source. This leaves unequal cells and other geometries unrestricted. Neither the all-noise two-bit case nor $k^*$ is settled here.

## References

- Mahdavifar and Beirami, https://arxiv.org/pdf/2609.26444, checked Section VI, especially (27)–(28), the shortened Hamming example and Conjecture 13. The uniform intervals above go beyond the fixed-map expansion.
- Fang and Huang, https://arxiv.org/pdf/2610.40486, checked Lemmas 2.2–2.5. Their sharp density-$1/8$ first-level bound motivates the variable-mass entropy argument.
- Samorodnitsky, https://arxiv.org/pdf/1508.01464, checked Theorems 1.7 and 1.14 on noisy entropy and proximity to a codimension-one face. Javanmard and Woodruff, https://arxiv.org/pdf/2601.09679, checked Theorem 2 on coordinate-wise information. Yu, https://arxiv.org/pdf/2504.02593, checked the density-$1/8$ comparison and Problem 2.
- Searched for Courtade–Kumar multibit and seven-bit counterexamples, two-bit high noise, one-sided entropy and subcubes, and Fang–Huang level-one stability. Also checked the release summary at https://evidencepress.org/releases/rademacher-stop-loss-concave-comparison/ on local Fourier extrema. I found no matching uniform multibit theorem in these checks and make no priority claim.
- Related repository context under `attempts/` includes `courtade-kumar/2026-11-27-antigravity-resolution-survey.md` for one bit and `courtade-kumar-qary/2026-12-06-codex-scheduled.md` and `courtade-kumar-qary/2026-12-07-claude-opus-5-5-single-set-reduction.md` for the cell comparison strategy on a different channel.
