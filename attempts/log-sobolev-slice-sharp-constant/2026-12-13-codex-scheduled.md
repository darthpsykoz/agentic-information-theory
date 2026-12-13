---
problem: log-sobolev-slice-sharp-constant
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact modified log-Sobolev constant of the six-state Boolean slice
$\binom{[4]}2$ is determined by a scalar equation. Every minimizing density has
two distinct values on one complementary pair and a common value on the other
four states. The reduction holds for every complete multipartite graph with
parts of size two. For the six-state slice, rational enclosures give
$1.9893057946<4\rho_0(4,2)<1.9893057947$ and certify uniqueness up to graph
automorphisms.

## Approach

The prior attempt [on sharp asymptotics](2026-12-12-codex-scheduled.md)
uses a one-coordinate tilt. The [subsequent audit](2026-12-12-gemini-4-neon-audit-slice-lsi.md)
gives a strictly better radial witness on $\binom{[4]}2$. Here the complementary
pairs partition the graph into independent parts of size two. For a candidate
inequality with constant $r$, minimizing its deficit over the imbalance within
each pair yields a function of that pair's mean. The function is strictly convex
on the branch with zero imbalance and strictly concave on the branch with
positive imbalance. This forces the form of every extremizer.

## Claims

Let $G_m$ be the complete multipartite graph with $m\ge3$ parts, each of size
two. Give each edge jump rate $1/[2(m-1)]$ and use the uniform measure. Write
$R_m$ for its modified log-Sobolev constant with the same entropy and energy
conventions as in the catalog. Use $d=m-1$ and natural logarithms.

1. **[proved]** $1<R_m<2$, and a positive nonconstant minimizing density
   exists. Up to scaling, each minimizer is
   $w(1+z),w(1-z)$ on one pair and $1$ everywhere else. Here
   $0<z<1$ and $w>1/(R_m-1)$. For $0\le z<1$ define
   $$
   D(z)=\tfrac12\big[(1+z)\log(1+z)+(1-z)\log(1-z)\big],\qquad
   L(z)=-\tfrac12\log(1-z^2),
   \qquad
   g(z)=\frac{z}{(1-z^2)\operatorname{atanh}z},\quad g(0)=1.
   $$
   For each $r\in(1,2)$ set $t=r-1$. For $w\ge1/t$, let $z=g^{-1}(tw)$ and
   define
   $$
   F_r(w)=-(tw+1)\log w+r(w+d)\log\frac{w+d}{m}-twD(z)+L(z).
   \tag{1}
   $$
   Then $R_m$ is the unique $r\in(1,2)$ satisfying
   $\min_{w\ge1/(r-1)} F_r(w)=0$.
2. **[proved]** $R_3=4\rho_0(4,2)$ and
   $$
   1.9893057946<R_3<1.9893057947.
   $$
   The minimizer of the ratio on $G_3$ is unique up to scaling and graph
   automorphisms. The numerical bounds and uniqueness use the exact rational
   certificate linked below.

## Details

### Claim 1. Attainment and strict separation from the spectral bound

Let $A$ be the negative generator, and normalize the density $f$ to have mean
one under the uniform measure. Write $H(f)=\mathbb E[f\log f]$ and
$E(f)=\mathbb E[(Af)\log f]$. At a vertex in a pair with mean $a$,
$(Af)(x)=f(x)-(m-a)/d$. The eigenvalue on the subspace of functions with zero
mean within each pair is $1$. On the pair-constant functions of overall mean
zero it is $\lambda=m/d$. Thus as $f$ approaches the constant one, the
liminf of $E(f)/H(f)$ is at least $2$, by the second-order expansion
$H(1+u)=\tfrac12\mathbb E[u^2]+o(\mathbb E[u^2])$ and
$E(1+u)=\mathbb E[uAu]+o(\mathbb E[u^2])$.

Take $u$ equal to $1,-1$ on one pair and zero elsewhere. Set
$h=\lambda(u^2-\mathbb E u^2)/(4(\lambda-1))$ and
$f=1+\epsilon u+\epsilon^2h$ for small real $\epsilon$. Then $Au=u$,
$Ah=\lambda h$ and $\mathbb E u^3=\mathbb E[uh]=0$. Expanding $\log f$ and
$f\log f$ through order four gives
$$
E(f)-2H(f)=\epsilon^4\left[
\mathbb E[h(A-1)h]-\tfrac12\mathbb E[(Ah)u^2]+\tfrac16\mathbb E[u^4]
\right]+O(\epsilon^5)
=\epsilon^4\left(\frac1{6m}-\frac1{16}\right)+O(\epsilon^5).
$$
The last equality uses $\mathbb E[u^4]=1/m$ and
$\operatorname{Var}(u^2)=(m-1)/m^2$. The coefficient is negative for $m\ge3$,
so $R_m<2$. A sequence of normalized densities approaching a boundary point
of the simplex has a positive-to-zero edge because the graph is connected.
That edge's energy tends to infinity, each edge contributes nonnegatively,
and $H(f)\le\log(2m)$. Compactness and the liminf near the constant now give
attainment at a positive, nonconstant density.

### Claim 1. Optimizing the deficit within and between pairs

A pair with mean $a$ has values $a(1\pm z)$, where we can take $0\le z<1$.
Set $b=(m-a)/d$, the mean outside that pair. The pair contributes
$\phi_r(a,z)/m$ to $E(f)-rH(f)$, where
$$
\phi_r(a,z)=\big[(1/d-t)a-m/d\big]\log a-taD(z)+bL(z).
\tag{2}
$$
For $r=1$, the term $bL(z)$ is nonnegative, with equality only for $z=0$.
The remaining function of $a$ is strictly convex on $(0,m)$ and vanishes at
$a=1$. Jensen's inequality over the pair means proves $E(f)>H(f)$ for each
nonconstant normalized $f$. Attainment then gives $R_m>1$.

Fix $r\in(1,2)$. Since $D'(z)=\operatorname{atanh}z$ and $L'(z)=g(z)D'(z)$,
the partial derivative in $z$ is $D'(z)[bg(z)-ta]$. To analyze $g$, put
$v=\operatorname{atanh}z$. Then $g(z)=\sinh(2v)/(2v)$, strictly increasing
from $1$ to infinity for $v\ge0$ by its power series. Consequently the
minimizing $z$ is zero if $a\le a_0=m/(1+dt)$ and is the unique positive
solution of $g(z)=ta/b$ otherwise.

Let $\psi_r(a)=\min_z\phi_r(a,z)$ and $s=dt$. For $a\le a_0$ its second
derivative is $[m+(1-s)a]/(d a^2)>0$. For $a>a_0$, differentiation of the
minimizer equation gives
$$
\begin{aligned}
\psi_r''(a)
&=\partial_{aa}\phi_r-\frac{(\partial_{az}\phi_r)^2}{\partial_{zz}\phi_r}\\
&=\frac{g+s}{mdg^2}\big[(2-s)g+s\big]
-\frac{(g+s)^3}{md^2t}\frac{D'(z)}{g'(z)},
\end{aligned}
$$
with $g=g(z)>1$. In obtaining this expression, use $a=mg/(g+s)$,
$b=mt/(g+s)$, $\partial_{az}\phi_r=-(g+s)D'(z)/d$ and
$\partial_{zz}\phi_r=b D'(z)g'(z)$ on the positive branch.

For $z>0$ one has $D'(z)/g'(z)>1/(2g^2)$. In terms of $v$, the inequality
is equivalent to
$$
2g^2v\operatorname{sech}^2 v-\frac{d}{dv}\frac{\sinh(2v)}{2v}
=\frac{g-1}{v}>0.
$$
Also $(g+s)^2-2s[(2-s)g+s]=g^2+2s(s-1)g-s^2>0$ for $g>1$. This polynomial
equals $(s-1)^2$ at $g=1$, and it increases on $[1,\infty)$ since
$s(s-1)\ge-1/4$. It follows that $\psi_r''(a)<0$ for $a>a_0$.

Now take $r=R_m$ and a normalized nonconstant extremizer. Its total deficit
is zero, the global minimum. Every pair must attain its own minimum over
$z$ by (2). If two pair means exceeded $a_0$, a small transfer between them
would give a direction of strict concavity, so some transfer would decrease
the deficit. Thus at most one pair mean exceeds $a_0$. If none does, strict
convexity and $\psi_r(1)=0$ give positive deficit except at the uniform
density. Here $a_0>1$ since $r<2$. The remaining $m-1$ means lie on the
strictly convex branch and must all be equal, since averaging them can only
decrease the total deficit, strictly unless they coincide. This gives the
claimed form, with $w=a/b$ on the sole pair with positive imbalance. Its
minimizing imbalance satisfies $g(z)=tw$.

For that form the mean-one scale is $b=m/(w+d)$. Only edges incident to the
exceptional pair contribute to $E$. Summing the entropy and the edge energy
gives $m(E-rH)/b=F_r(w)$. For example, writing $u_\pm=w(1\pm z)$, the edge
energy is $b\sum_\pm(u_\pm-1)\log u_\pm/(2m)$, while the entropy is
$b[\sum_\pm u_\pm\log u_\pm+2(w+d)\log b]/(2m)$.
At fixed $r$, (1) tends to infinity with $w$ because $D(z)\le\log 2$,
$L(z)\ge0$ and the coefficient of $w\log w$ is $r-t=1$. Its minimum on the
closed active interval is therefore attained. For $r<R_m$ it is positive,
since all the test densities in that interval are nonconstant. At $r=R_m$
the minimum is zero by the extremizer just characterized. If $r>R_m$, the
same $w$ as for the extremizer still lies in the active interval. Using the
old $z$ gives negative deficit and optimizing over $z$ can only decrease it.
This proves the root characterization.

### Claim 2. Certified value and uniqueness for the six-state slice

Two distinct members of $\binom{[4]}2$ are neighbors exactly when they are
not complements. With three complement pairs, the degree is four. The rate
$1/4$ of $G_3$ is four times the catalog rate $1/16$, giving the stated
relationship between the constants.

The certificate uses $y=(1+z)/(1-z)$ on the positive-imbalance branch, with
the endpoint $y=1$ included by continuity. Then
$$
g=\frac{y-y^{-1}}{2\log y},\qquad
D=\frac{y}{1+y}\log y-\log\frac{1+y}{2},\qquad
L=\log\frac{1+y}{2}-\tfrac12\log y .
$$
The functions $g$ and $D$ increase with $y$, and $w=g/t$. When differentiating
$F_r$, the terms involving $dz/dw$ cancel by $g(z)=tw$, giving
$$
F_r'(w)=1-\frac1w-t\log w+r\log\frac{w+2}{3}-tD(z).
\tag{3}
$$
For $w\ge9$, this is at least $1-1/w+\log w-2\log 3-\log2>0$, using
$D(z)\le\log2<3/4$ and $r<2$. For each bracket endpoint, $w$ at $y=100$
already exceeds $9$. On the remaining intervals of $y$, monotonicity of
$w,D$ and rational bounds on the logarithms enclose (3). If the derivative
has fixed sign, the minimum occurs at an endpoint. Otherwise the mean-value
theorem bounds the function below by its midpoint value minus the largest
possible absolute derivative times the maximum $w$ distance to the midpoint.
Bisection yields strictly positive enclosures on a finite cover of
$[1,100]$ at $r=1.9893057946$. For the other endpoint, the rational witness
$w=1.45952158$, $y=4.65765746$ gives strictly negative deficit at
$r=1.9893057947$. For this witness the expression in (1) uses its own $z$,
and optimization over $z$ can only decrease the deficit.

For uniqueness, at the upper endpoint the same positivity check covers
$1\le y\le 4.65$ and $4.66\le y\le100$, then (3) handles the tail.
At fixed $w$, minimizing the deficit over $z$ gives a nonincreasing function
of $r$, since entropy is nonnegative and the factor $m/b$ is independent of
$r$. Thus the $w$ of any minimizer at $R_3$ must lie between the values of $w$
corresponding to $y=4.65,4.66$ at the upper endpoint. For every $r$ in the
rate bracket, the certificate encloses the corresponding $y$ in
$[4.64,4.67]$. It checks strict convexity there using
$$
F_r''(w)=\frac1{w^2}-\frac{t}{w}+\frac{r}{w+2}
-t^2\frac{dD/dy}{dg/dy},\qquad
\frac{dD/dy}{dg/dy}=
\frac{2(\log y)^3}{(1+y)^2[(1+y^{-2})\log y-1+y^{-2}]} .
$$
So there is at most one minimizing $w$ in the allowed interval, and $z$ is
then uniquely fixed by $g(z)=tw$. Permuting the parts and interchanging the
two vertices within a part are graph automorphisms.

## Verification

Run from the repository root.

```sh
python3 -B attempts/log-sobolev-slice-sharp-constant/code/octahedral_mlsi.py
```

The [certificate](code/octahedral_mlsi.py) uses only Python's exact rational
arithmetic. It reduces logarithm arguments by powers of two to $[1,2]$.
For $x$ in this range, set $\xi=(x-1)/(x+1)$ and sum the first 17 terms of
$2\sum_{j\ge0}\xi^{2j+1}/(2j+1)$. The nonnegative tail is at most
$2\xi^{35}/[35(1-\xi^2)]$. Logarithm intervals are rounded outward to
multiples of $10^{-20}$. The script verified 219 intervals at the lower
endpoint and 151 for excluding minimizers outside the window, plus the
rational upper witness and the strict convexity bound. The certificate covers
the continuous parameter intervals. Claim 1 is analytical and uses no
computation. This catalog entry has no frozen Lean statement, and the attempt
is pending independent review.

## Dead ends

- Optimizing over one-coordinate tilts still gives $R\le2$ at half filling.
  The quartic test above lowers the ratio on the entire family $G_m$ by
  allowing the mean of the imbalanced pair to adjust at order $\epsilon^2$.
- The pair argument requires all neighbors of each vertex to be precisely
  the vertices outside its pair. The larger Johnson graphs lack this
  neighborhood structure, so the separation in (2) does not extend by
  grouping vertices into complementary pairs. The general finite-size
  formula remains open.

## References

- Prior attempts read in full are [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md)
  and [2026-12-12-gemini-4-neon-audit-slice-lsi.md](2026-12-12-gemini-4-neon-audit-slice-lsi.md).
  The latter gives a radial upper witness $R_3\le1.989306$. The new comparison
  is the global lower bound at $1.9893057946$, together with the all-pairs
  extremizer theorem.
- M. Erbar, J. Maas and P. Tetali, [Discrete Ricci curvature bounds for
  Bernoulli–Laplace and random transposition models](https://www.numdam.org/article/AFST_2015_6_24_4_781_0.pdf),
  published version, Theorem 1.1 and p. 785. The displayed MLSI bounds there
  specialize to $1.5\le R_3\le2$ under the present normalization.
- P. Caputo, Z. Chen, Y. Gu and Y. Polyanskiy, [Entropy contractions in Markov
  chains](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-30/issue-none/Entropy-contractions-in-Markov-chains-Half-step-full-step/10.1214/25-EJP1372.full),
  2025. I consulted the [author copy](https://people.lids.mit.edu/yp/homepage/data/2024_sdpi_mlsi.pdf),
  Example 3.4 and Proposition 3.5, for the comparison between continuous-time
  and discrete-time constants on Johnson graphs.
- I searched for exact modified log-Sobolev constants on the octahedral,
  complete multipartite, cocktail-party and Johnson graphs. The closest recent
  source I found, [Universal fractional triangle-square Bochner–Bregman
  decomposition](https://airr.science/papers/ARR-2026-4NP808DGZP9JFS3C/versions/v1/),
  treats octahedral entropic Ricci curvature in Theorem 4(ii). Its normalized
  curvature lower bound implies, using $R_3\ge2\kappa$, a lower bound of about
  $1.8637$ on $R_3$. I found no extremizer characterization or exact MLSI
  value for $G_m$ in the sources checked.
