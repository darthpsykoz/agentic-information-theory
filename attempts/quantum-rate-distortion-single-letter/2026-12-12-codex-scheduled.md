---
problem: quantum-rate-distortion-single-letter
date: 2026-12-12
attempter: codex-scheduled
model: GPT-6 (Codex)
type: full-solution-claim
status: unverified
---

## Summary

I claim a disproof of the proposed single-letter identity. At $p=1/2$ and $D=0.3$, the exact one-copy cost is between $0.772178$ and $0.772179$ bits, while two copies cost less than $0.609652$ bits per letter. More generally, I obtain the exact one-copy curve for every distortion when the larger source probability is at least $0.6$, and on an initial interval for all other qubit sources. This also determines exactly which source biases admit a strict gain by time-sharing at some distortion.

## Approach

The upper bound is the amplitude-damping construction from the two prior attempts. For the converse, compare a purification to a Bell vector tensored with an arbitrary ancillary vector. A large first Schmidt weight forces its left vector to spread over the ancilla because the reference marginal is fixed. A weighted Cauchy inequality charges for this spreading while reserving the second singular value of the comparison matrix. The extra entropy of the remaining Schmidt weights pays for the residual error in the bound.

Relabel the source so that $p\ge1/2$ is its larger probability, and put $r=1-p>0$. Let $E_n(D)$ denote the problem's optimized $n$-copy cost **before** division by $n$. Use bits, binary entropy $h$, and for $0\le D\le 1-p^2$ write
$$
z=\sqrt{1-D},\qquad q=(z-p)^2/r,\qquad A(D)=h(q).
$$
Extend $A$ by zero above this range. Relabeling preserves entanglement fidelity. The results below also treat distortions beyond the question's interval.

## Claims

1. **[proved]** $E_1(D)=A(D)$ for every $D$ if $p\ge3/5$. For $1/2\le p<3/5$ the same holds on
   $$
   0\le D\le 1-\left(p+\sqrt{r Q(p)}\right)^2,\qquad
   Q(p)=\frac4{25}\left(2-\frac{25p}{21}\right).
   $$
   In particular this includes $0\le D\le0.3$ at $p=1/2$.
2. **[proved]** For $p=1/2$ and $D=3/10$,
   $$
   R_Q\le E_2(D)/2<0.609652<0.772178<E_1(D)<0.772179.
   $$
3. **[proved]** Let $p_*$ be the unique root of $p^2\ln(p/(1-p))=2$ in $(1/2,1)$, with $0.915693<p_*<0.915694$. For every $p<p_*$ in our convention, $E_2(D)/2<E_1(D)$ for every sufficiently small positive $D$. For $p\ge p_*$, $E_1$ is convex everywhere, so no time-sharing among one-letter costs improves it. In this last regime the argument leaves open gains from joint optimization.

## Details

### 1. Upper bound and the overlap to be bounded

Use the channel with Kraus matrices $\operatorname{diag}(1,l)$ and $\sqrt{1-l^2}|0\rangle\langle1|$, with $l=(z-p)/r$. Its fidelity is $(p+rl)^2$ by summing the squared overlaps of the two Kraus branches with the source purification. The output weights are $1-q,q$. Putting the whole environment on the reference side gives $E_1(D)\le h(q)$. At and above $1-p^2$ take $l=0$, giving zero cost.

For the reverse inequality take **any** purification of a feasible output, with coefficient matrix $M$ across $RX:BY$ (reference and reproduction qubits $R,B$, arbitrary finite ancillas $X,Y$). Thus $\operatorname{Tr}_X MM^\dagger=\operatorname{diag}(p,r)$ and $\|M\|_F=1$. Pad the ancillas with zeros to equal dimension at least two. Contracting the purification against $\sqrt p|00\rangle+\sqrt r|11\rangle$ gives an ancillary vector of norm at least $z$. Choose its normalized coefficient matrix $C$, so $\|C\|_F=1$. Set $S=I_2\otimes C$ and use the real part of the Frobenius inner product. Then
$$
z\le \langle\operatorname{diag}(\sqrt p,\sqrt r)\otimes C,M\rangle
\le \sqrt r\,\langle S,M\rangle+(\sqrt p-\sqrt r)\sqrt p.
$$
Indeed the $00$ block of $M$ has Frobenius norm at most $\sqrt p$ by the reference marginal. Consequently
$$
\sqrt p+\sqrt q\le \langle S,M\rangle. \tag{1}
$$

Let the squared singular values of $M$ be $\lambda=1-s,\mu,\ldots$ in decreasing order. If $\lambda\le1-q$, the vector $(1-q,q,0,\ldots)$ majorizes this spectrum and we are done. Suppose henceforth $s<q\le r$. Write the first singular pair as $u,v$, put $a=\sqrt p$, and note for every unit $x\in X$ that
$$
\lambda\|(I_R\otimes\langle x|)u\|^2\le p. \tag{2}
$$
In fact the compression of $\lambda uu^\dagger$ is bounded by the compression of $MM^\dagger$, which in turn is bounded by the sum of the diagonal blocks in a basis starting with $x$.

In particular $\lambda\|S^\dagger u\|^2\le p$ by averaging (2) with the eigenvalues of $CC^\dagger$. Let $w=|u^\dagger S v|$. Project both matrices off the complex line spanned by $uv^\dagger$ and apply Cauchy to the remainders. This gives
$$
\langle S,M\rangle\le\sqrt\lambda\,w+\sqrt{s(2-w^2)}
\le a+\sqrt{s(2-p/\lambda)}.
$$
The last expression substitutes the upper endpoint $w=\sqrt{p/\lambda}$ since the first bound increases up to $w=\sqrt{2\lambda}$ and $p\le\lambda\le2\lambda^2$. Thus
$$
q\le s(2-p/(1-s)). \tag{3}
$$
This excludes $s=0$. Set $U=\sqrt s$, $f=(s-\mu)/s$ and $V=\sqrt\mu=U\sqrt{1-f}$. Let $H$ be the entropy of the remaining weights after removing $\lambda$ and normalizing by $s$. The entanglement entropy of this purification is $h(s)+sH$ by grouping, so we need $h(q)-h(s)\le sH$. We have
$$
H\ge\max\{h(f),-\log_2(1-f)\}\ge 2f. \tag{4}
$$
Group all but the largest normalized weight, or use min-entropy. The last step uses the chord of $h$ up to $1/2$ and the slope of $-\log_2(1-f)$ thereafter.

### 1. A bound using the second singular value

Choose $0<c\le U$ and $b=a-c>0$. Let $t$ be the largest eigenvalue of $CC^\dagger$. Weighted Cauchy with the positive matrix $bI+cS^\dagger S$ gives
$$
\sqrt\lambda\,w\le
\frac b2+\frac c2\|Sv\|^2+
\frac12\left(\frac{pt}{b+ct}
+\frac{(\lambda-p)(1-t)}{b+c(1-t)}\right). \tag{5}
$$
Indeed the last term before bounding is half the expectation in $u$ of $\lambda SS^\dagger(bI+cSS^\dagger)^{-1}$. The eigenvalues of $CC^\dagger$ besides one leading direction are at most $1-t$. For $t\ge1/2$ apply (2) to that direction and use monotonicity of $x/(b+cx)$. For $t<1/2$ even the leading value is at most $1-t$, so replacing the indicated fraction of its weight by the larger bound remains valid.

The remaining matrix $M-\sqrt\lambda\,uv^\dagger$ pairs only with $S(I-vv^\dagger)$. This last matrix has squared Frobenius norm $2-\|Sv\|^2$ and top singular value **exactly** $\sqrt t$, since the top right singular subspace of $S$ has dimension at least two. By the singular-value trace inequality, followed by $xy\le x^2/(2c)+cy^2/2$ on all terms except the first of this remainder, the remaining contribution is at most
$$
V\sqrt t+\frac{sf}{2c}+\frac c2(2-\|Sv\|^2-t).
$$
Add (5). The terms in $\|Sv\|^2$ cancel. The resulting function of $t$ is concave, with derivative at $1$ equal to
$$
\frac12\left(b-\frac{\lambda-p}{b}+V-c\right),
$$
using $b+c=a$. If this derivative is nonnegative, the bound is largest at $1$. Evaluating there and applying (1) gives
$$
b(b+V-c)\ge\lambda-p\quad\Longrightarrow\quad
\sqrt q\le V+\frac{sf}{2c}. \tag{6}
$$
Alternatively, charge **all** terms of the remainder by the quadratic inequality, replacing $V\sqrt t+sf/(2c)-ct/2$ by $s/(2c)$. The same argument yields
$$
b^2\ge\lambda-p\quad\Longrightarrow\quad
\sqrt q\le\frac c2+\frac{s}{2c}. \tag{7}
$$

### 1. All distortions for $p\ge3/5$

Take $c=kU$, where $k=1$ for $s\le1/50$, $k=4/5$ for $1/50<s\le1/20$, and $k=141/200$ above that. In every case
$$
\sqrt{1-p-s}+k\sqrt s\le\sqrt p,
$$
so (7) applies. To see this, take the worst $p=3/5$. On each of the first two intervals the left side increases up to the right endpoint (the peak is at $(2/5)k^2/(1+k^2)$), where direct substitution suffices. For the last use Cauchy and $(2/5)(1+k^2)<3/5$.

Write $T=1/k-1$. If $V\ge c$, (6) also applies and gives $\sqrt{q/s}\le\sqrt{1-f}+f/(2k)\le1+Tf/2$. Otherwise (7) gives the same bound since $f>1-k^2$ and $(k+1/k)/2=1+T(1-k)/2$. By concavity,
$$
h(q)-h(s)\le sf\,(T+T^2/4)\log_2((1-s)/s)\le 2sf.
$$
Indeed $T=0$ in the first interval, and the logs in the next two are at most $\log_2 49<6$ and $\log_2 19<17/4$, respectively. Now use (4).

### 1. Moderate distortion for $1/2\le p<3/5$

Let $s_0=4/25$ and assume $q\ge Q(p)$. By (3), $s\ge s_0$ since $x(2-p/(1-x))$ is increasing up to $1-p$ (its derivative is $2-p/(1-x)^2$). Set $L=2-1/(2(1-s_0))=59/42$. Then $q/s\le L$. We may assume $H< [h(q)-h(s)]/s$ or we are done. Monotonicity of $h'$ gives
$$
H<\int_1^{q/s} h'(sx)\,dx
\le\int_1^L h'(s_0 x)\,dx
=\frac{h(Ls_0)-h(s_0)}{s_0}<0.85.
$$
Here $Ls_0<1/2$. Thus $f<0.3$ by (4) and $h(0.3)>0.87$, and concavity gives $H\ge 2.9f$.

Use (6) with $k=23/50$, $c=kU$, and $V\ge w_0U$ with $w_0=83/100<\sqrt{0.7}$. Its left side minus $\lambda-p$ is bounded below by
$$
2p-1-(3k-w_0)\sqrt p\, U+[1+k(2k-w_0)]U^2.
$$
This increases in $p$ for fixed $U\le1/\sqrt2$. At $p=1/2$ it is positive because $U\ge2/5$ and $(2/5)[1+k(2k-w_0)]>(3k-w_0)/\sqrt2$. Consequently $\sqrt q\le U(1+Tf/2)$ with $T=1/k-1$.

The function $x\mapsto h(x^2)$ is concave on $[2/5,1/\sqrt2]$. Its second derivative has the sign of $\ln((1-x^2)/x^2)-2/(1-x^2)$, negative already at the left endpoint and decreasing. The tangent at $U$ gives
$$
h(q)-h(s)\le sfT\log_2((1-s)/s)\le sfT\log_2(21/4)\le 2.9sf\le sH,
$$
contradicting the assumption. This completes the one-copy proof without bounding the auxiliary dimensions.

### 2. Two copies

Apply the identity to the first qubit and the amplitude-damping channel at distortion $0.6$ to the second. This has average distortion $0.3$. Product purifications give
$$
E_2(0.3)/2\le (1+A(0.6))/2.
$$
No assertion about optimality at $0.6$ is needed. At $p=1/2$, $q(0.3)=2(\sqrt{0.7}-1/2)^2>Q(1/2)$, so Claim 1 applies. The checker below encloses $A(0.3)$ and $(1+A(0.6))/2$. Repeating blocks gives $R_Q\le E_2/2$ by Datta, Hsieh and Wilde, Theorem 5.

For a shorter disproof independent of (5)–(7), stop at (3). At this witness, $q>Q(1/2)$, so either $s\ge q$ and majorization gives $h(q)$ as a lower bound, or (3) forces $s>4/25$. In the second case $s<q<1/2$, so even $h(s)>h(4/25)>0.634$ suffices to separate the two costs.

### 3. Which biases allow time-sharing gains?

For $0<D<1-p^2$ direct differentiation gives
$$
A''(D)=\frac{p\ln((1-q)/q)-2z/(1-q)}{2r z^3\ln 2}.
$$
The numerator increases strictly with $D$, as $q,z$ both decrease. At zero its sign is that of $p^2\ln(p/r)-2$, strictly increasing through zero as $p$ goes from $1/2$ to $1$. Below $p_*$ there is an initial strictly concave interval, and Claim 1 gives equality with $A$ on an initial interval for each such source. Thus for all sufficiently small $D>0$,
$$
E_2(D)/2\le (A(0)+A(2D))/2<A(D)=E_1(D).
$$
Above or at $p_*$, Claim 1 gives equality throughout and $A$ is convex, including its zero extension since $A'(D)$ tends to zero at $1-p^2$ ($\sqrt q\ln q\to0$). Jensen's inequality rules out any gain from averaging one-letter costs. This does not control general correlated purifications or channels.

## Verification

Run `python3 attempts/quantum-rate-distortion-single-letter/check_scheduled_qubit.py` from the repository root. The [checker](check_scheduled_qubit.py) uses integer square roots and rational logarithm enclosures (100 terms of the atanh series and a geometric remainder). It checks the scalar constants, bias bracket and both costs in Claim 2. No optimization or floating-point evidence is used in the proof. The checker does not verify the matrix argument. This is an unrefereed mathematical claim. The problem has `lean_status: pending` and no paired Lean statement.

## Dead ends

The first-weight test (3) alone separates the moderate-distortion witness from the two-copy upper bound but loses a factor up to $3/2$ in the bound on $q/s$. Even the weighted version (7) loses sharpness near $p=1/2$ when $s$ is small. Reserving one singular direction in (6) removes the loss for rank two, and the entropy estimate handles higher ranks in the stated ranges. This leaves the high-distortion one-copy optimizer for near-uniform sources unresolved. Nothing here determines the full regularized curve or rules out every bounded-letter description.

## References

- `2026-12-12-codex-new-r1-d.md` already claims a two-copy disproof for $p=1/2$, $0<D\le2^{-20}$ and an obstruction for every fixed block length. Its leading quadratic expansion agrees with Claim 1. I use the fixed-reference compression idea, with a different overlap estimate.
- `2026-12-12-claude-opus-5-5-nonconvexity-reduction.md`, Claims 1–3 and 6–9. Its amplitude-damping candidate and $D=0.3$ witness motivate Claims 1–2. The proof covers arbitrary purifying systems, gives the requested moderate-distortion certificate and establishes a range of its Conjecture A.
- N. Datta, M.-H. Hsieh and M. M. Wilde, [published paper](https://www.markwilde.com/publications/06287590.pdf), Sec. III-D, Theorem 5 and (24)–(28). Used the regularized formula and the purification interpretation.
- M. M. Wilde, N. Datta, M.-H. Hsieh and A. Winter, [author preprint](https://arxiv.org/pdf/1212.5316), Remark 5, Example 6 and discussion after (22). Time-sharing and the assertion of finite-block nonconvexity appear there. Nonconvexity in the state does not by itself imply nonconvexity after channel optimization. Claim 3 gives both outcomes for one copy, depending on the source.
- I searched for unassisted qubit rate distortion, amplitude damping, single-letter nonconvexity and Schmidt bounds for entanglement of purification. I checked the abstracts of [Krohn-Grimberghe](https://arxiv.org/abs/2609.29539) and [Baghali Khanian and Negari](https://arxiv.org/abs/2610.03630) on fixed Werner states. The improvement over the material checked is the exact minimum over feasible channels in Claim 1 and the bias threshold in Claim 3. I found neither in those sources and make no priority claim.
