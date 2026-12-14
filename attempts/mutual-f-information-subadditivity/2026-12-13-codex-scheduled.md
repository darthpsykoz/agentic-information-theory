---
problem: mutual-f-information-subadditivity
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The generator $x\log x+\lambda(\sqrt{x}-1)^2$ gives subadditive mutual
$f$-information exactly for $0\le\lambda\le\lambda_*$, where
$10.9980605952<\lambda_*<10.9980605953$. Abin and Gohari's sufficient
coefficient for the same normalization is $2/3$. The proof gives
the sharp universal comparison between the Hellinger subadditivity gap
and the Shannon information of the two outputs. It also classifies the
entire span obtained by including reverse KL.

## Approach

The general mathematical criterion in
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) reduces
subadditivity to a four-atom test. I first tried to extract explicit generator
conditions from its weak-observation limit. For squared Hellinger the
finite change in the normalization of the joint likelihood is decisive.
Writing the test in terms of square-root likelihoods permits Cauchy–Schwarz
at fixed joint normalization. The equality condition determines an
extremizing positive two-point likelihood law.

## Claims

1. **[proved]** Define
   $$
   K(h)=2h^2\log h-h^2+1,\qquad
   L(h)=2h\sqrt{h^2+3}-\frac{3h^2+4h+1}{2},\qquad
   h_0=\frac{5+4\sqrt2}{7}.
   $$
   The sharp constant is
   $$
   \lambda_* = \min_{h>h_0}\frac{K(h)}{L(h)}.
   $$
   Among convex generators of the form
   $f(x)=a x\log x-b\log x+\lambda(\sqrt{x}-1)^2$ with real coefficients,
   subadditivity holds exactly when $\lambda\ge0$ and
   $a-b\ge\lambda/\lambda_*$. Equivalently, for the squared Hellinger
   generator $H(x)=(\sqrt x-1)^2$ and $Y\perp Z\mid X$,
   $$
   I_H(X;Y,Z)-I_H(X;Y)-I_H(X;Z)\le\lambda_*^{-1} I(Y;Z).
   $$
   The comparison constant is approached by two conditionally i.i.d. binary
   observations of a binary input.

2. **[proved]** The minimum in Claim 1 is unique and occurs at
   $7.634865<h<7.634866$. Rational enclosures certify
   $10.9980605952<\lambda_*<10.9980605953$. For the specific coefficient
   $\lambda=11$, put $P(X=1)=1/208250$ and use two conditionally i.i.d.
   binary observations, each with
   $P(Y=1\mid X=1)=3455/10^8$ and
   $P(Y=1\mid X=0)=(208250-3455)/(208249\cdot10^8)$.
   The subadditivity gap is strictly between $2.65\cdot10^{-18}$ and
   $2.66\cdot10^{-18}$.

## Details

### 1. Sharp comparison and characterization

Use the necessary and sufficient criterion (1) of
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), also
checked in Claim 3 of
[2026-12-12-claude-opus-5-5-referee-majorization.md](2026-12-12-claude-opus-5-5-referee-majorization.md).
For a positive pair $A,B$ with $EA=EB=1$, put $c=EAB$, $d=c-1$ and define
the slack
$$
\begin{aligned}
S_f(A,B)&=T_f(A,B)+T_f(B,A)-f''(1)d-F_f(A,B),\\
T_f(A,B)&=E[A(B-1)f'(A)]+dE[f(A)-Af'(A)],\\
F_f(A,B)&=cEf(AB/c)-Ef(A)-Ef(B).
\end{aligned}
$$
The test is $S_f\ge0$. It suffices to check pairs on at most four atoms.
The slack is linear in $f$ and adding any multiple of $x-1$ leaves it
invariant. All the generators under study are smooth on $(0,\infty)$.
For $f(x)=x\log x$, the $T_f$ terms cancel the $\log A$ and $\log B$ terms
in $F_f$, so $S_f=c\log c-c+1$. For $f(x)=-\log x$, one has
$T_f(A,B)=d(1-E\log A)$ and
$F_f=-dE[\log A+\log B]+c\log c$, so $S_f=-(c\log c-c+1)$.

Write $U=\sqrt{A}$, $V=\sqrt{B}$, $h=\sqrt c$, and $e=EUV$. Then
$0<e\le\min(1,h)$ by Cauchy–Schwarz. Representing $H$ by the
affine-equivalent $2-2\sqrt x$ in the slack gives
$$
S_H=\frac{3h^2+1}{2}+2he-E[(UV+h^2)(U+V)].
$$
Here $E(U+V)^2=2(1+e)$ and $E(UV+h^2)^2=h^2(1+2e+h^2)$. Therefore
$$
S_H\ge \frac{3h^2+1}{2}+2he-h\sqrt{2(1+e)(1+h^2+2e)}. \tag{2}
$$
For fixed $h$, the derivative of the right side with respect to $e$ is
$$
h\left(2-\frac{h^2+3+4e}{\sqrt{2(1+e)(1+h^2+2e)}}\right).
$$
The numerator squared minus four times the radicand is $(h^2-1)^2$.
Thus the right side decreases in $e$, strictly unless $h=1$. Using
$e\le1$ in (2) now gives $S_H\ge-L(h)$ for every $h>0$. The sign of
$-L(h)$ follows by subtracting the squares of its two positive terms:
$$
\left(\frac{3h^2+4h+1}{2}\right)^2-4h^2(h^2+3)
=\frac{(h-1)^2}{4}(-7h^2+10h+1).
$$
In particular $L(h)>0$ exactly for $h>h_0$.

For every $h>1$, the bound $S_H\ge-L(h)$ is attained. Let $s<t$ be
the roots of
$$
z^2-(h^4+h^2)z+h^4=0
$$
and let $A=B$ have masses $(t-1)/(t-s)$ and $(1-s)/(t-s)$ at $s$ and
$t$. The polynomial is positive at zero and negative at one, so
$0<s<1<t$. This gives $EA=EB=1$ and
$EA^2=(s+t)EA-st=h^2$. Also $e=1$. For either value $z$ of $A$,
$(z+h^2)/\sqrt z=\sqrt s+\sqrt t$ because $\sqrt{st}=h^2$.
Thus $UV+h^2$ is proportional to $U+V$ on both atoms, giving equality
in (2). Conversely, when $h>1$ equality requires $e=1$, hence $U=V$
almost surely. Proportionality then forces the indicated two values
and the mean fixes their masses.

For $h>h_0$, the ratio $K/L$ is positive and continuous, tends to
infinity as $h\downarrow h_0$ because $K(h_0)>0$, and tends to infinity
as $h\to\infty$ because $L(h)/h^2\to1/2$ and $K(h)/h^2\to\infty$.
It therefore attains a positive minimum. If $\lambda\ge0$ and
$a-b\ge\lambda/\lambda_*$, then the slack of the mixture is
$(a-b)K(h)+\lambda S_H\ge0$ for every $h>0$. For $h>h_0$ this follows
from the minimum ratio, and for $h\le h_0$ both contributions are
nonnegative. Conversely, for $\lambda\ge0$ the pair attaining
$-L(h)$ at a minimizing $h$ has negative slack whenever
$a-b<\lambda/\lambda_*$. If $\lambda<0$, take independent, positive,
nonconstant $A,B$ of mean 1 on two points each, so $c=1$. Substitution
in the displayed formula for $S_H$ gives
$S_H=2(1-E\sqrt A)(1-E\sqrt B)>0$ while the KL and reverse KL
slacks vanish. This proves the classification for convex generators.
The admitted coefficients indeed yield convex generators, since
$ax+b+\lambda\sqrt{x}/2=x^2 f''(x)$ and nonnegativity at zero and
infinity requires $b,a\ge0$ whenever $f$ is convex.

For Shannon information, conditional independence gives
$I(X;Y)+I(X;Z)-I(X;Y,Z)=I(Y;Z)$. Linearity in the generator then gives
the claimed comparison from the endpoint $f=x\log x+\lambda_* H$.
To see sharpness with identical observations directly, choose the
optimizing law of $A=B$ and let each observation have rare likelihood
column $A$ with output weight $\varepsilon$. The other column is
$A'=1-\varepsilon(A-1)/(1-\varepsilon)$. The conditional laws are positive
for $\varepsilon$ small. Their subadditivity gap is
$$
\varepsilon^2F_f(A,A)+2\varepsilon(1-\varepsilon)F_f(A,A')
 +(1-\varepsilon)^2F_f(A',A').
$$
The second term divided by $\varepsilon^2$ tends to $-2T_f(A,A)$ by
the derivative of $F_f$ in its second column at 1.
For the last term write $A'=1+uv$ with $Ev=0$ and
$u=-\varepsilon/(1-\varepsilon)$, $v=A-1$. After normalizing
$f'(1)=0$, Taylor's formula gives
$F_f(1+uv,1+uv)=f''(1)u^2Ev^2+o(u^2)$. Indeed the joint likelihood is
$1+2uv+O(u^2)$ and the two marginal likelihoods are $1+uv$.
Thus the rescaled gap tends to $-S_f(A,A)$. For $H$ this limit is
$L(h)>0$ and for KL it is $-K(h)<0$, so the ratio tends to $1/\lambda_*$.

Abin and Gohari's Theorem 1 gives the differential sufficient condition
$$
g(x)+\frac{2(g'(x)-\eta)^2}{-g''(x)}
\le 2\eta+(x-1)m,\qquad g(x)=x^2f''(x),
$$
for some constants $\eta>0$ and $m\in\mathbb R$. For this mixture with
$a=1$, $b=0$, $\lambda>0$, one has $g(x)=x+(\lambda/2)\sqrt{x}$.
Growth at infinity forces $\eta=1$, since $g'(x)\to1$ and
$-g''(x)$ is proportional to $x^{-3/2}$. At $x=1$ the sufficient
condition then requires $1+3\lambda/2\le2$. Thus $2/3$ is the
largest coefficient supplied by that differential condition, as well
as the endpoint in their Example 1.

### 2. Uniqueness and certification

For a real coefficient $\ell$ put $G_\ell(h)=K(h)-\ell L(h)$ on
$[1,\infty)$. It satisfies $G_\ell(1)=G_\ell'(1)=0$ and
$G_\ell''(1)=4+\ell/4$. Differentiation gives
$$
K'''(h)=\frac4h,\qquad
L'''(h)=\frac{54}{(h^2+3)^{5/2}}.
$$
Their ratio is strictly increasing for $h\ge1$, because the log
derivative is $(4h^2-3)/(h(h^2+3))>0$. Consequently $G_\ell''$ first
decreases then increases, allowing one of these intervals to be empty.

Let $\ell_-=10.9980605952$, $\ell_+=10.9980605953$,
$h_-=7.634865$, and $h_+=7.634866$. The rational checks below prove
$G_\ell''(6)>0$, $G_\ell'(6)<0$ and
$G_\ell'(h_-)<0<G_\ell'(h_+)$ at both endpoints of the coefficient
interval, hence throughout by linearity in $\ell$.
Because $G_\ell'(1)=0$ and $G_\ell'(6)<0$, the second derivative is
negative somewhere in $(1,6)$. It has exactly two zeros there by its
shape and its positive values at 1 and 6. Therefore $G_\ell'$ starts
positive, crosses zero once before 6, and crosses zero once after 6
in $(h_-,h_+)$. The only candidates for a global minimum of $G_\ell$
on $[1,\infty)$ are 1 and that last critical point.

At $\ell_-$, the supporting tangent at $h_-$ bounds $G_{\ell_-}$ on
$[h_-,h_+]$ below by the positive number
$G_{\ell_-}(h_-)+(h_+-h_-)G_{\ell_-}'(h_-)$. At $\ell_+$,
$G_{\ell_+}(h_-)<0$. Since the minimum ratio is attained, this certifies
the strict coefficient enclosure. At $\ell=\lambda_*$ the unique
interior minimum of $G_\ell$ has value zero, so the minimizing ratio
occurs only there. The finite witness at $\lambda=11$ uses the stated
rational prior and channel, with its information evaluated from the
marginal and joint columns directly.

## Verification

The analytic argument proves the exact threshold. The following
Python 3 code certifies its decimal enclosure and the finite binary
counterexample with rational bounds. It uses no floating-point operations.
For the logarithm on $[1,2]$ the remainder bound comes from the
geometric majorant of the omitted terms of the atanh series. Powers
of 2 reduce all other positive arguments to that interval. Integer
square root gives outward square-root bounds. This check concerns the
scalar signs and the finite witness. The catalog entry has Lean status
pending and has no frozen statement.

```python
from fractions import Fraction as Q
from math import isqrt

def unit_log_bounds(x):
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    total, power = Q(0), t
    for j in range(48):
        total += 2 * power / (2 * j + 1)
        power *= t * t
    return total, total + 2 * power / (97 * (1 - t * t))

def log_bounds(x):
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    while x < 1:
        x *= 2
        shift -= 1
    lo, hi = unit_log_bounds(x)
    offsets = sorted(shift * endpoint for endpoint in unit_log_bounds(Q(2)))
    return lo + offsets[0], hi + offsets[1]

def root_bounds(x):
    scale = 10**36
    root = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(root, scale), Q(root + 1, scale)

def g_bounds(h, ell):
    log_lo, log_hi = log_bounds(h)
    s_lo, s_hi = root_bounds(h*h + 3)
    polynomial = (3*h*h + 4*h + 1) / 2
    constant = 1 - h*h + ell * polynomial
    return (
        constant + 2*h*h * log_lo - 2*ell*h * s_hi,
        constant + 2*h*h * log_hi - 2*ell*h * s_lo,
    )

def slope_bounds(h, ell):
    log_lo, log_hi = log_bounds(h)
    s_lo, s_hi = root_bounds(h*h + 3)
    return (
        4*h * log_lo - ell * (2*(2*h*h + 3)/s_lo - 3*h - 2),
        4*h * log_hi - ell * (2*(2*h*h + 3)/s_hi - 3*h - 2),
    )

ell_lo, ell_hi = Q("10.9980605952"), Q("10.9980605953")
h_lo, h_hi = Q("7.634865"), Q("7.634866")
for ell in (ell_lo, ell_hi):
    second_at_6_lo = 4 * (log_bounds(Q(6))[0] + 1) - ell * (
        12 * (72 + 9) / root_bounds(Q(39))[0]**3 - 3
    )
    assert second_at_6_lo > 0
    assert slope_bounds(Q(6), ell)[1] < 0
    assert slope_bounds(h_lo, ell)[1] < 0 < slope_bounds(h_hi, ell)[0]
assert g_bounds(h_lo, ell_lo)[0] + (h_hi-h_lo)*slope_bounds(h_lo, ell_lo)[0] > 0
assert g_bounds(h_lo, ell_hi)[1] < 0

def generator_bounds(x):
    log_lo, log_hi = log_bounds(x)
    s_lo, s_hi = root_bounds(x)
    # The Hellinger term is x + 1 - 2 sqrt(x).
    return x * log_lo + 11 * (x + 1 - 2*s_hi), x * log_hi + 11 * (x + 1 - 2*s_lo)

def information_bounds(columns, prior):
    lo, hi = Q(0), Q(0)
    for column in columns:
        output = sum(p * entry for p, entry in zip(prior, column))
        for p, entry in zip(prior, column):
            a, b = generator_bounds(entry / output)
            lo += p * output * a
            hi += p * output * b
    return lo, hi

p = Q(1, 208250)
prior = (1-p, p)
rare = (Q(208250 - 3455, 208249 * 10**8), Q(3455, 10**8))
single = (rare, tuple(1-x for x in rare))
joint = [tuple(x*y for x, y in zip(a, b)) for a in single for b in single]
single_lo, single_hi = information_bounds(single, prior)
joint_lo, joint_hi = information_bounds(joint, prior)
assert Q("2.65e-18") < joint_lo - 2*single_hi
assert joint_hi - 2*single_lo < Q("2.66e-18")
print("Sharp coefficient enclosure and finite binary witness certified.")
```

## Dead ends

The weak-observation limit with one likelihood column approaching 1
only probes the second-order expansion of the normalization $EAB$.
For the sharp mixture the optimizing normalization is $h^2>58$, so
that limit misses the obstruction. Treating the product moment as fixed
and keeping the exact square-root dependence in (2) exposes it.
The same factorization uses $E[(\sqrt{A}+\sqrt{B})^2]=2+2E\sqrt{AB}$.
It leaves the pure-power question for exponents in $((\sqrt5-1)/2,1)$
open here.

## References

- [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md) and
  [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) develop
  the general criterion. The
  [referee report](2026-12-12-claude-opus-5-5-referee-majorization.md)
  checks it and gives a pure Hellinger counterexample.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
  Learning*, Cambridge University Press, 2025, §7.8. I checked the
  conditional-independence formulation in the authors' prepublication
  copy. [Author copy](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=160)
- H. Abin and A. Gohari, *On the Subadditivity of Mutual f-Information*,
  Theorem 1 and Example 1, with the calculation in Appendix D. Example 1
  gives a sufficient coefficient of $2/3$ for the same generator.
  I checked arXiv v1 and searched by exact title and author for a journal
  version. [arXiv:2610.21231v1](https://arxiv.org/html/2610.21231v1)

Searches combining “mutual f-information”, “subadditivity”, “Hellinger”,
“KL”, and “sharp coefficient” found the sufficient example above and
work on other definitions of $f$-information. The sources checked did
not give the fixed-normalization extremum (2), the sharp coefficient,
or the corresponding converse with two identical conditional channels.
