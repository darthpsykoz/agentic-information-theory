---
problem: mutual-f-information-subadditivity
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

A single four-state input law and two binary observations rule out every convex
generator with a corner at 1. This removes the regularity hypothesis from the
bounded-size test of [the earlier attempt](2026-12-12-codex-new-r1-a.md). The
result is an analytic criterion on positive pairs with at most four atoms, and
all failures admit strictly positive binary channel witnesses on at most four
input states.

## Approach

Keep one observation fixed and make the second a symmetric perturbation of an
uninformative binary observation. The fixed observation changes the joint
output law, so a state with zero perturbation can contribute to the first-order
joint information. The construction places enough mass on such states to
expose any derivative jump at 1. Once differentiability at 1 is forced,
successive rare-output limits recover the scalar inequality from the earlier
attempt. The details include that argument to make the characterization
self-contained.

## Claims

1. **[proved]** Put $\kappa=f'_+(1)-f'_-(1)$. There are strictly positive binary
   channels on four input states, one parametrized by $t\in(0,1)$, for which
   $$
   \lim_{t\downarrow0}
   \frac{I_f(X;Y,Z_t)-I_f(X;Y)-I_f(X;Z_t)}{t}
   \ \ge\ \frac{\kappa}{800}.
   $$
   The channels and prior in this statement are independent of $f$.

2. **[proved]** For a convex $f:(0,\infty)\to\mathbb R$ with $f(1)=0$, the
   following conditions are equivalent.

   - $I_f$ is subadditive over all finite product channels with arbitrary
     dependent inputs.
   - The inequality holds for conditionally independent binary observations of
     every input law with at most four states, using strictly positive channels.
   - The function $f$ is differentiable on $(0,\infty)$, $k=f''(1)$ exists and
     is finite, and the following test holds. For every positive pair $(A,B)$
     with a law on at most four atoms and $EA=EB=1$, write $c=EAB$, $d=c-1$ and
     $$
     \begin{aligned}
     F(A,B)&=cE f(AB/c)-E f(A)-E f(B),\\
     T(A,B)&=E[A(B-1)f'(A)]+dE[f(A)-Af'(A)].
     \end{aligned}
     $$
     Then
     $$
     F(A,B)\ \le\ T(A,B)+T(B,A)-k d. \tag{1}
     $$

## Details

### 1. A binary-channel witness for a corner at 1

Let $X$ have masses $(1,1,3,45)/50$. Give $Y=0$ the conditional probabilities
$(7/8,1/4,1/24,1/4)$, so the marginal probabilities $q_y$ of $Y$ are $(1/4,3/4)$.
Define $A_y(x)=P(Y=y\mid X=x)/q_y$, set $v=(1,-1,0,0)$, and take
$P(Z_t=\pm 1\mid X=x)=(1\pm tv(x))/2$ independently of $Y$ given $X$.
Here $Ev=0$, so $Z_t$ is fair. Expectations are over $X$.

Put $m_y=E[A_yv]$. For $z=+1$ the joint likelihood ratio on $(x,y,z)$ is
$A_y(x)(1+tv(x))/(1+tm_y)$. The contribution for $z=-1$ replaces $t$ by
$-t$. Thus $I_f(X;Y,Z_t)$ is the average of $H(t)$ and $H(-t)$, with
$$
H(u)=\sum_y q_y (1+um_y)
E f\!\left(\frac{A_y(1+uv)}{1+um_y}\right),\qquad H(0)=I_f(X;Y).
$$
For any of the positive likelihoods $a=A_y(x)$, the derivative at zero
of $a(1+uv(x))/(1+um_y)$ is $a(v(x)-m_y)$. The right derivative minus the
left derivative of its perspective term in $H$ is
$$
|a(v(x)-m_y)|\bigl(f'_+(a)-f'_-(a)\bigr).
$$
This follows by composing with the appropriate one-sided derivative of $f$
on each side. The derivative of the prefactor contributes the same term on
both sides. If $v(x)=m_y$, the likelihood is constant and the jump vanishes.
Every summand's jump is nonnegative. Keeping the terms at $a=1$ therefore
gives a lower bound of $\kappa L/2$ on the first-order joint gain, where
$$
L=\sum_y q_y E[{\bf 1}_{\{A_y=1\}}|v-m_y|].
$$
The same differentiation at $a=1$ gives
$\lim_{t\downarrow0}I_f(X;Z_t)/t=\kappa E|v|/2$.

In the specified example $m_0=1/20$ and $m_1=-1/60$. For both outputs
the second and fourth states have $A_y=1$. The second contributes $1/50$
to $L$, because $\sum_y q_y m_y=0$ and $1+m_y>0$. The fourth contributes
$(45/50)\sum_y q_y |m_y|=(45/50)(1/40)$. The first and third states have
$A_y\ne1$ for each output. Consequently $L=17/400$ and $E|v|=16/400$,
which proves Claim 1. Every quantity is taken at a positive likelihood
ratio, including when $f(0)=+\infty$.

### 2. Necessity of the scalar test

For product channels, putting $X=(X_1,X_2)$ yields conditionally independent
observations with $I_f(X;Y_i)=I_f(X_i;Y_i)$, by summing out the input that
does not affect the conditional likelihood. Conversely choose $X_1=X_2=X$.
It follows in particular that the first condition in Claim 2 implies the
second.

Assume the second condition. Claim 1 forces differentiability at 1.
A corner at any fixed $r\ne1$ is then ruled out by a two-state version of
the perspective calculation. Give the first state a mass $p$ in
$(0,\min(1,1/r))$. Use
$A=(r,(1-pr)/(1-p))$ as one likelihood column of $Y$ with marginal weight
$\lambda>0$ sufficiently small, and use $(1-\lambda A)/(1-\lambda)$ for the
other column. These channels are strictly positive. Use a nonconstant
mean-zero $v$ for the fair binary $Z_t$, scaling the permitted range of $t$
if needed. In the first state for the column $A$, the factor
$|r(v(1)-EAv)|$ is positive because $EAv$ is a strict convex combination
of the two values of $v$. Hence a corner at $r$ would give a strictly
positive first-order joint gain. The term $I_f(X;Z_t)$ is $o(t)$ by
differentiability at 1, contradicting subadditivity. Thus $f$ is
differentiable everywhere and its derivative is continuous by convexity.
Subtracting $f'(1)(x-1)$ preserves each information and also preserves
$F$, $T$ and $k$ in (1). Use the resulting normalization $f'(1)=0$.

Write $A_y=P(Y=y\mid X)/P(Y=y)$ and $B_z=P(Z=z\mid X)/P(Z=z)$ for arbitrary
positive channels, with respective weights $q_y$ and $r_z$. The joint
output weight is $q_y r_z E[A_yB_z]$. The subadditivity gap is exactly
$$
\sum_{y,z} q_y r_z F(A_y,B_z). \tag{2}
$$
We will use
$$
\left.\frac{d}{du}F(A,1+u(B-1))\right|_{u=0}=T(A,B), \tag{3}
$$
which follows by differentiating $c(u)=1+ud$ and the argument
$A(1+u(B-1))/c(u)$. The derivative of the single-column term
$E f(1+u(B-1))$ vanishes at zero because $E(B-1)=0$.

Use a prior on at most four states. For fixed positive $A$ of mean 1,
take a binary first observation with column $A$ of weight $\lambda$ and
complement $1-\lambda(A-1)/(1-\lambda)$. Fix the other binary observation.
Divide (2) by $\lambda$ and let $\lambda\downarrow0$. Since $F(1,B)=0$
and (3) also applies with the arguments exchanged, the resulting inequality is
$$
\sum_z r_z K(A,B_z)\le0,\qquad K(A,B)=F(A,B)-T(B,A). \tag{4}
$$

The second derivative at 1 must exist. For this step take three uniform
states, $v=(1,0,-1)$, and $A=1\pm h(1,-1,0)$ for fixed $0<h<1$.
With $B=1+uv$, continuity of $f'$ and $f(1)=f'(1)=0$ give
$$
K(A,1+uv)
=u\ell_A(v)-E[(A-1)f'(1+uv)]+o(|u|).
$$
Here $\ell_A(v)$ is the derivative of $F(A,1+uv)$ at zero, calculated
as in (3). In $T(B,A)$
the extra factor $uv$ in $B(A-1)f'(B)$, and the term multiplying
$d=uE[Av]$, contribute $o(|u|)$. Now apply (4) to
$B_+=1+tv$, $B_-=1-sv$ with weights $s/(s+t)$ and $t/(s+t)$.
Dividing by $st/(s+t)$ cancels the linear terms. Applying the inequality
for each choice of sign in $A$ yields
$$
\mp\frac h3\left(\frac{f'(1+t)}{t}-\frac{f'(1-s)}{-s}\right)
\le o(1) \qquad (s,t\downarrow0).
$$
The error tends to zero with $s,t$ independently, since it is a sum of
one remainder divided by $s$ and another divided by $t$. The slope
difference therefore tends to zero. Comparing any two positive-side
slopes to a single sufficiently small negative-side slope gives the
Cauchy criterion, and the two sides have a common finite limit $k=f''(1)$.

For any fixed $B$ of mean 1, the same expansion along $B-1$ now gives
$$
\left.\frac{d}{du}K(A,1+u(B-1))\right|_{u=0}=T(A,B)-k d.
$$
Apply (4) using $B$ with weight $\lambda$ and its complementary column.
Divide by $\lambda$ and let $\lambda\downarrow0$ again. With $K(A,1)=0$,
this yields $K(A,B)\le T(A,B)-k d$, proving (1).

### 3. Sufficiency and boundary laws

Suppose the third condition in Claim 2 holds. Fix any finite support for
$(A,B)$ and the moments $E1=EA=EB=1$ and $EAB=c>0$. With $c$ fixed, the
difference between the left and right sides of (1) is linear in the
weights. It attains a maximum on the nonempty compact polytope of
weights with those moments. At an extreme maximizing point at most four
weights are positive. Indeed, five positive weights would admit a
nonzero perturbation supported on them that preserves all four moments,
contradicting extremality. Hence (1) holds on every finite support.

Average (1) in (2). Each term on its right vanishes in the average.
For example $\sum_z r_z(B_z-1)=0$ pointwise and
$\sum_z r_z(E[A_yB_z]-1)=0$ for every $y$, which eliminate both
terms of $T(A_y,B_z)$. Exchanging the channels handles $T(B_z,A_y)$, and
the same identities eliminate $d$. This gives subadditivity for positive
channels.

For other channels drop zero-prior states and unused outputs. If
$f(0)=+\infty$ and a remaining single-channel likelihood is zero,
the right side is infinite. If every remaining likelihood is positive,
the positive-channel result applies. If $f(0)<\infty$, add a vanishing uniform-noise component
to each channel. With the fixed positive prior, every likelihood is
bounded above by $1/\min_x P_X(x)$, including the joint likelihoods.
The extension of $f$ is continuous and bounded on that compact interval.
Thus terms whose output weight tends to zero vanish and all other
terms converge by continuity. This proves the first condition and
finishes the equivalence.

## Verification

The proof is for the written mathematical question. The problem has
`lean_status: pending` and no paired frozen Lean declaration.
This is a mathematical full-solution claim awaiting independent review.
The earlier attempt supplies the smooth-case strategy and the scalar
formula. Claim 1 is the added argument that makes the fixed alphabet bound
unconditional.

This exact rational check recomputes the first-order coefficient and tests
the construction for $f(x)=|x-1|$ directly from the joint and marginal laws.
It checks the finite arithmetic rather than the general derivative proof.

```python
from fractions import Fraction as Q

prior = [Q(1, 50), Q(1, 50), Q(3, 50), Q(45, 50)]
p_zero = [Q(7, 8), Q(1, 4), Q(1, 24), Q(1, 4)]
v = [1, -1, 0, 0]
y_channel = [[p, 1 - p] for p in p_zero]

def mean(values):
    return sum(p * x for p, x in zip(prior, values))

q_y = [mean([row[y] for row in y_channel]) for y in range(2)]
likelihoods = [[row[y] / q_y[y] for row in y_channel] for y in range(2)]
m = [mean([a * x for a, x in zip(column, v)]) for column in likelihoods]
contribution = sum(
    q * mean([abs(x - shift) if a == 1 else 0 for a, x in zip(column, v)])
    for q, column, shift in zip(q_y, likelihoods, m)
)
assert q_y == [Q(1, 4), Q(3, 4)]
assert m == [Q(1, 20), -Q(1, 60)]
assert contribution == Q(17, 400)
assert contribution - mean([abs(x) for x in v]) == Q(1, 400)

def absolute_information(channel):
    marginals = [mean(list(column)) for column in zip(*channel)]
    return mean([
        sum(abs(entry - marginal) for entry, marginal in zip(row, marginals))
        for row in channel
    ])

for t in (Q(1, 4), Q(1, 100), Q(1, 10000)):
    z_channel = [[(1 + t*x) / 2, (1 - t*x) / 2] for x in v]
    joint_channel = [
        [a * b for a in y_row for b in z_row]
        for y_row, z_row in zip(y_channel, z_channel)
    ]
    gap = (
        absolute_information(joint_channel)
        - absolute_information(y_channel)
        - absolute_information(z_channel)
    )
    assert gap == t / 400
```

## Dead ends

Making both observations weak at the same scale leaves all three information
terms at the corner to first order. Their first-order gap is proportional to
$E|U+V|-E|U|-E|V|\le0$, with $U,V$ the centered column perturbations under
the product of the output weights and the input prior. This does not exclude
a corner. In Claim 1 only the second observation tends to uninformative and
the covariance term $m_y$ shifts joint ratios on the large fourth state.

## References

- [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md), especially
  Claim 2 and its Dead Ends section. This gives (1) under differentiability
  at 1 and an unbounded matrix test without that assumption.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Sec. 7.8. I checked the authors' prepublication copy for the product-channel
  question and the total-variation obstruction, and the publisher listing for
  the chapter. The TV obstruction there concerns a single generator. [Author
  copy](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=160)
  · [Cambridge chapter listing](https://www.cambridge.org/highereducation/books/information-theory/CFF2F02ED54398148B7D8AA26E55B2BC/f-divergences/8061434DD7E3F01ECD87052F510162D3)
- H. Abin and A. Gohari, *On the Subadditivity of Mutual f-Information*,
  Sect. II and App. A. Theorem 1 gives a sufficient condition under four
  continuous derivatives. The general regularity requirement and the
  four-input, binary-output equivalence do not follow from that sufficient
  condition. I located the arXiv v1 and no journal version. [arXiv:2610.21231v1](https://arxiv.org/pdf/2610.21231)
- H. Abin et al., *A Class of Subadditive Information Measures and their
  Applications*, abstract and Abin–Gohari's summary in Sect. III. Their
  binary-alphabet reduction is for product divergences related to variational
  information. [arXiv:2601.15639](https://arxiv.org/abs/2601.15639)

Searches used “mutual f-information” with “subadditivity”, “necessary”,
“differentiability”, “binary”, and “total variation”, and the exact
Abin–Gohari title with “publication DOI”. The sources checked yielded no
general exclusion of a corner at 1 and no fixed-size characterization for
the product-of-marginals definition over all convex generators.
