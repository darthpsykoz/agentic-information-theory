---
problem: gilbert-elliott-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee check of `2026-12-12-codex-new-r1-d.md`. That
attempt claims that on no open subset of the parameter domain is the Gilbert–Elliott capacity
given by a finite formula built from arithmetic, algebraic functions and univariate
differentially algebraic (DA) functions.

**Verdict: confirmed.** I re-derived every step:
- the renewal face, in exact arithmetic;
- the Han–Marcus and Adamczewski–Dreyfus–Hardouin hypotheses, against the papers;
- the Baire transfer to interior points;
- the closure argument.

I found no error, only places where hypotheses deserve to be spelled out (Details §1).

I also give a **strengthening that avoids Adamczewski–Dreyfus–Hardouin (ADH)**. The method:
- vary two face parameters at once, not one;
- the second derivative of the face entropy becomes the two-variable Lambert-type series
  $\Psi(c,z)=\sum_n c^n/(1+zq^n)$;
- a pole-counting linearisation shows that all mixed partials of $\Psi$ are algebraically
  independent.

The consequence is that the excluded class grows to formulas using **arbitrary** one-variable
analytic functions, such as Gamma, zeta or Lambert $W$, and not only DA ones. This matches the
class of the sibling hidden-Markov result. A further extension to two-variable DA functions is
given as a sketch. Single parameter points, and formulas using functions of three or more
built-up arguments, remain open.

## Approach

1. Check the capacity formula and its hypotheses on the whole domain.
2. Recompute the renewal face exactly. Verify $w_n$ against matrix powers with rational
   arithmetic.
3. Check the analytic inputs against the published texts:
   - Han–Marcus Theorem 1.1, both conditions;
   - ADH Theorem 1.2, Case Q, with its fields $K$ and $F_0$ and its Euler derivation.
4. Re-prove the transfer and closure steps.
5. Look for a stronger theorem. The sibling HMM attempt excludes arbitrary unary functions by
   counting the growth of transcendence degree, which needs a function of at least two
   variables. The face has three free parameters ($b,g,p_B$), so I fix the eigenvalue ratio
   $q=\mu/\lambda$ and let both the leading eigenvalue $\lambda$ and the mixture ratio $z$ vary.

Notation, as in the attempt: $u=(b,g,p_G,p_B)$ and $D=\{0<b,g<1,\ 0<p_G<p_B<1/2\}$. Entropy is in
nats, $\bar H$ is the noise entropy rate and $C=1-\bar H/\ln 2$. For a germ $f$ in variables $t$,
$J_N(f)=\{\partial^\gamma f:|\gamma|\le N\}$.

## Claims

1. **[proved]** (Check of the attempt's Claim 1.) Let $R$ be the attempt's rational curve. For a
   dense residual set of $u\in D$, the germ $t\mapsto C(u+R(1+t)-R(1))$ is differentially
   transcendental over $\mathbb C(t)$. The argument in `2026-12-12-codex-new-r1-d.md` is correct;
   the hypotheses it uses are verified in Details §1.
2. **[proved]** (Check of the attempt's Claim 2.) Neither $C$ nor $\bar H$ equals, on any
   nonempty open subset of $D$, a finite composition of:
   - field operations;
   - algebraic adjunctions;
   - univariate DA functions;

   with arbitrary complex constants. This also follows from Claim 5, without ADH.
3. **[proved]** (New.) Fix $0<q<1$. The mixed partials $\partial_c^i\partial_z^j\Psi$,
   $i,j\ge0$, of
   $$\Psi(c,z)=\sum_{n\ge0}\frac{c^n}{1+zq^n}$$
   are algebraically independent over $\mathbb C(c,z)$ on every nonempty open subset of the
   connected domain $U=\{|c|<1\}\times(\mathbb C\setminus\{-q^{-n}\})$.
4. **[proved]** (New.) Let $\sigma(\lambda,z)$ be the face surface defined in Details §3, with
   $q=2/3$. It passes through $u_*=R(1)=(7/20,1/15,0,5/14)$ and contains the attempt's curve.
   - For all $N\ge2$:
     $$\operatorname{trdeg}_{\mathbb C(\lambda,z)}\mathbb C(\lambda,z)\big(J_N(\bar H\circ\sigma)\big)\ \ge\ \binom N2-2.$$
   - There is a dense residual set $\mathcal R\subset D$ such that, for every $u\in\mathcal R$
     and every $N\ge2$, the germ $f_u(t)=\bar H(u+\sigma(3/4+t_1,1+t_2)-u_*)$ satisfies
     $$\operatorname{trdeg}_{\mathbb C(t)}\mathbb C(t)(J_Nf_u)\ge\binom N2-2.$$
   - Consequently, by Kolchin's theorem on the differential dimension polynomial, $f_u$
     satisfies no nonzero algebraic PDE over $\mathbb C(t_1,t_2)$.
5. **[proved]** (New, stronger exclusion.) Let $\mathcal E_1$ be the class of analytic germs
   at points of $D$ obtained in finitely many steps from the coordinates and complex
   constants by:
   - field operations;
   - adjoining an analytic germ that is a root of a nonzero polynomial with coefficients in
     the field generated so far;
   - $h\circ g$, with $h$ an **arbitrary** one-variable analytic germ at the value of a
     previously built $g$.

   Then neither $C$ nor $\bar H$ agrees with an element of $\mathcal E_1$ on any nonempty open
   subset of $D$. The attempt's class is contained in $\mathcal E_1$.
6. **[sketch]** Claim 5 also holds when the formula may additionally use steps
   $H(g_1,g_2)$, where $H$ is a two-variable analytic germ satisfying some nonzero algebraic
   PDE over $\mathbb C(v_1,v_2)$. Examples are fixed-parameter Appell or Horn functions of two
   built-up arguments, or $\Gamma(g_1+g_2)$.
7. **[proved]** (Minor check of the attempt's Dead ends.)
   - If $b+g=1$, the states are i.i.d. and $C=1-h_2(gp_G+bp_B)$. So the problem file's
     statement that the belief distribution has no atoms whenever $0<p_G<p_B<1/2$ fails on
     this hypersurface.
   - If $b+g\ne1$, both symbol matrices are invertible:
     $\det P\,\mathrm{diag}(\Pr[e\mid G],\Pr[e\mid B])=(1-b-g)\Pr[e\mid G]\Pr[e\mid B]\ne0$.
8. **[heuristic]** None of Claims 1–6 shows that $\bar H$, as a function of all four
   parameters, satisfies no algebraic PDE. A four-variable PDE restricted to a surface is not
   a PDE on that surface. Unlike the sibling HMM statement, that four-variable PDE question
   remains open here.

## Details

### §1. Check of the attempt (Claims 1–2)

**Capacity formula.** The catalog statement defines $C_{\rm GE}=1-\bar H(E)$. Mushkin and
Bar-David state that the channel is indecomposable for $-1<\mu<1$, $\mu=1-g-b$ (p. 1277,
footnote, and p. 1281). This covers $b,g\in(0,1)$, and their Prop. 4 (2.29) gives the same
capacity. In any case $I(X^n;Y^n)=H(Y^n)-H(E^n)\le n-H(E^n)$, with equality for uniform
i.i.d. inputs, so the identity holds on all of $D$ and on the closed face $p_G=0$.

**Renewal face (re-derived).** I use $x=1-b$, $y=1-g$, $d=1-p_B$ and
$M=P\,\mathrm{diag}(1,d)$.
- $\operatorname{tr}M=x+yd$ and $\det M=d(x+y-1)$.
- With the attempt's definitions, $x+y-1=1/4+h$. So $\operatorname{tr}M=5/4$ and
  $\det M=3/8$, and the eigenvalues are $3/4$ and $1/2$.
- After an error the state is $B$, so the zero-run law is
  $w_n=e_B^\top M^nPe_B\,(1-d)\in\operatorname{span}(\lambda^n,\mu^n)$.
- Two conditions fix it: $w_0=y(1-d)=h$, and $\sum w_n=1$ (errors recur, since the spectral
  radius of $M$ is below one). The system $\begin{psmallmatrix}1&1\\4&2\end{psmallmatrix}$ is
  invertible, so $w_n=A\lambda^n(1+zq^n)$.
- Both formulas were verified exactly (check 1).

Stationary renewal theory gives $r=1/(1+\sum nw_n)=b(1-d)/(b+g)$, verified exactly, and
$\bar H=r\sum_nT_nh(w_n/T_n)$. The telescoping
$T_nh(w_n/T_n)=-w_n\ln w_n+T_n\ln T_n-T_{n+1}\ln T_{n+1}$ is correct ($T_0=1$, $T_n\ln T_n\to0$).
So $\bar H=-r\sum w_n\ln w_n$. Numerically this lies inside the Mushkin–Bar-David sandwich at
$n=20$ (check 3).

The decomposition $\sum w\ln w=\ln A+(\ln\lambda)A(12+2z)+AF(z)$ is checked numerically to
machine precision. So is $F''=L$ with $L(z)-\tfrac13L(\tfrac23z)=1/(1+z)$ (check 5).

**ADH hypotheses.** I read Theorem 1.2 in the JAMS version (34 (2021) 475–503, pp. 476–478).
- Case Q there has $K=\mathbb C(x^{1/*})$, $\rho f(x)=f(qx)$ with $q$ not a root of unity,
  derivation $\partial=x\,d/dx$, and $F_0$ the Puiseux series field.
- Its conclusion: a solution in $F_0$ of a monic linear $\rho$-equation with coefficients in
  $K$ either lies in $K$ or is hypertranscendental over $K$.
- $L$ has a Taylor series at $0$ (radius $1$) and solves the homogenised order-2 equation
  after division by the leading coefficient $c(1+qz)$.
- DA over $\mathbb C(z)$ with $d/dz$ is equivalent to DA over $K$ with $x\,d/dx$.
- A polynomial differential relation near $z=1$ continues to $z=0$, because $L$ is
  meromorphic on $\mathbb C$ with simple poles at $-(3/2)^n$ and nonzero residues.
- $L\in\mathbb C(z^{1/m})$ would make $L(s^m)$ rational with infinitely many poles.

The step is sound. Ishizaki's 1998 theorem on affine first-order equations, cited by ADH, is
another route.

**Han–Marcus hypotheses.** I read Theorem 1.1 in arXiv v4. It has two conditions at
$\varepsilon_0$:
1. for every output symbol $a$, some column $j$ with $\Phi(j)=a$ is strictly positive;
2. every column is either all zero or strictly positive.

For the pair chain $(S,E)$ the column $(G,e')$ has entries $P_{iG}\Pr[e'\mid G]$, and $(B,e')$
similarly. At $p_G=0$ only column $(G,1)$ vanishes. Columns $(G,0)$ and $(B,0)$ are positive
for $a=0$, and column $(B,1)$ is positive for $a=1$. Both conditions hold.

The entropy rate is therefore real-analytic on a neighbourhood of every face point with
$b,g\in(0,1)$ and $p_B\in(0,1)$. To stay within stochastic matrices one can write
$p_G=s^2$. On $D$ all entries are positive, so the rate is analytic there too.

The curve $R$ has zero $p_G$-component. So the $t$-Taylor coefficients of $f_u$ are polynomials
in $(b,g,p_B)$-partials of this analytic function. They are real-analytic on the convex, hence
connected, set $D$ and continuous up to $u_*$. Numerically, $\bar H$ moves away from the face
value linearly in $p_G$ (slope about $0.158$ nats per unit $p_G$), as expected (check 4).

**Transfer and closure.**
- The minor argument is correct: linear independence of finitely many power series gives a
  nonzero finite minor, which persists on an open dense set. Countably many monomial sets
  then give a residual set by Baire.
- In the closure step, a nonzero leading coefficient at the chosen $u$ keeps each algebraic
  relation nontrivial on the curve.
- DA germs form a differential field closed under algebraic extension and under composition
  with nonconstant DA inner germs.

No gap.

### §2. Proof of Claim 3 (two-variable Lambert series)

$\Psi$ is holomorphic on $U$, since the tail terms tend to $1$ uniformly on compacta. On
$|z|<1$,
$$\Psi=\sum_{k\ge0}f_k(c)z^k,\qquad f_k(c)=\frac{(-1)^k}{1-cq^k}.$$
The pole $c=q^{-k}$ of $f_k$ is simple, and distinct $k$ give distinct poles.

*Reduction.* Suppose a nonzero polynomial relation among finitely many partials holds on an
open subset of $U$. If the subset is real, the holomorphic extension vanishes on a totally real
open set, hence on a complex neighbourhood. In either case the relation holds on all of the
connected $U$, in particular near $z=0$.

On $z\ne0$, $z^j\partial_z^j=\mathcal D(\mathcal D-1)\cdots(\mathcal D-j+1)$ with
$\mathcal D=z\partial_z$. So the relation can be rewritten over $\mathbb C(c,z)$ in the variables
$Z_{ij}=\partial_c^i\mathcal D^j\Psi$. Clear denominators and choose a nonzero
$P\in\mathbb C[c,z][Z]$ of least total degree with $P(\Psi)\equiv0$.

*Some first derivative survives.* Some $P_{Z_{ij}}(\Psi)\not\equiv0$. Otherwise each nonzero
$P_{Z_{ij}}$ is a smaller relation; and if all $P_{Z_{ij}}$ are zero polynomials then $P$ lies
in $\mathbb C[c,z]\setminus\{0\}$, which is impossible.

*Coefficients.* Comparing coefficients in $z$ is an identity of rational functions of $c$,
first for $|c|<1$ and then on all of $\mathbb C$.
- Let $s$ be the least $z$-order among the series $P_{Z_{ij}}(\Psi)$.
- Let $q_{ij}(c)$ be their $z^s$-coefficients. They are rational, with poles only at
  $q^{-k}$, $k\le s$.

*Linearisation.* Take $m>s$ and $G=\sum_{k<m}f_kz^k$. Then $\Psi-G=f_mz^m+O(z^{m+1})$,
and $\partial_c^i\mathcal D^j(\Psi-G)=m^jf_m^{(i)}z^m+O(z^{m+1})$. Taylor-expanding $P$ in the
$Z$ variables:
- $P_{Z_{ij}}(G)\equiv P_{Z_{ij}}(\Psi)\pmod{z^m}$;
- coefficients below order $s$ vanish;
- quadratic terms have order $\ge2m>m+s$.

Hence
$$\sum_iQ_i(c,m)\,f_m^{(i)}(c)=-[z^{m+s}]P(G),\qquad Q_i(c,m)=\sum_jq_{ij}(c)m^j.$$
The right side involves only $f_0,\dots,f_{m-1}$, so it is regular at $c=q^{-m}$.

*Pole count.* Let $r$ be the largest $i$ with $Q_i\not\equiv0$ as a polynomial in $m$; such an
$i$ exists because some $q_{ij}\neq0$. Near $c=q^{-m}$:
- $f_m^{(i)}=(-1)^m\,i!\,q^{mi}(1-cq^m)^{-i-1}$, a pole of order exactly $i+1$;
- the $q_{ij}$ are regular there for $m>s$.

So the left side has a pole of order $r+1$ unless $Q_r(q^{-m},m)=0$.

That cannot happen for all large $m$. As $c\to\infty$, each nonzero $q_{rj}$ satisfies
$q_{rj}(c)\sim\kappa_jc^{e_j}$ with $\kappa_j\ne0$ and $e_j\in\mathbb Z$. Let $e^*=\max e_j$
and let $j^*$ be the largest $j$ with $e_j=e^*$. The term
$\kappa_{j^*}q^{-me^*}m^{j^*}$ strictly dominates all the others as $m\to\infty$:
- against a term with $e_j<e^*$, by the exponential factor $q^{m(e^*-e_j)}\to0$;
- against a term with $e_j=e^*$ and $j<j^*$, by the factor $m^{j-j^*}\to0$.

So $Q_r(q^{-m},m)\neq0$ for all large $m$, which is a contradiction. $\square$

The same proof works for any complex $q$ with $0<|q|<1$. Check 7 confirms the statement exactly
on a finite window, with a negative control.

### §3. Proof of Claim 4 (face surface, transfer)

*The surface.* Fix $q=2/3$. For $(\lambda,z)$ near $(3/4,1)$ put
$$\mu=q\lambda,\quad \alpha=\Big[\tfrac1{1-\lambda}+\tfrac z{1-\mu}\Big]^{-1},\quad h=\alpha(1+z),\quad
d=\frac{\lambda\mu}{\lambda+\mu-1+h},\quad y=\frac h{1-d},\quad x=\lambda+\mu-dy,$$
and $\sigma(\lambda,z)=(1-x,\,1-y,\,0,\,1-d)$.

These are the attempt's formulas with $(3/4,1/2)$ replaced by $(\lambda,\mu)$:
- $\operatorname{tr}M=\lambda+\mu$;
- $\det M=d(\lambda+\mu-1+h)=\lambda\mu$;
- $w_0=h$.

As in §1, $w_n=\alpha(\lambda^n+z\mu^n)$. Also $\sigma(3/4,z)=R(z)$, and $\sigma$ is rational and
lies in the relative interior of the face near $(3/4,1)$. All of this is checked exactly at 12
rational points (check 2).

*Face formula.* Let $S=\sum nw_n=\alpha\big(\lambda/(1-\lambda)^2+z\mu/(1-\mu)^2\big)$ and
$r=1/(1+S)$. Then
$$\bar H\circ\sigma=-r\big[\ln\alpha+S\ln\lambda+\alpha\Phi\big],\qquad
\Phi(\lambda,z)=\sum_n\lambda^n(1+zq^n)\ln(1+zq^n),\qquad
\partial_z^2\Phi=\Psi(\lambda q^2,z).$$

*Transcendence degree.* Let $K=\mathbb C(\lambda,z)$ and $K_1=K(\ln\alpha,\ln\lambda)$.
- $K_1$ is closed under $\partial_\lambda,\partial_z$, since the derivatives of $\ln\alpha$
  and $\ln\lambda$ are rational, and $\operatorname{trdeg}_KK_1\le2$.
- Since $\Phi=(-\bar H\circ\sigma/r-\ln\alpha-S\ln\lambda)/\alpha$ with $r,S,\alpha\in K$, we
  have $J_N(\Phi)\subset K_1(J_N(\bar H\circ\sigma))$.
- $J_{N-2}(\Psi(\lambda q^2,z))\subset J_N(\Phi)$, because a linear change of variables
  preserves the $K$-span of the partials of each order.
- By Claim 3 these $\binom N2$ partials are algebraically independent over $K$.

Hence $\operatorname{trdeg}_KK(J_N(\bar H\circ\sigma))\ge\binom N2-2$.

*Transfer to interior points.* This follows the attempt's argument, with two variables.
- For each $N$ fix a set $B_N$ of at least $\binom N2-2$ multi-indices such that
  $\{\partial^\gamma f_{u_*}\}_{\gamma\in B_N}$ is algebraically independent over
  $\mathbb C(t)$. (Here $f_{u_*}=\bar H\circ\sigma$, shifted.)
- Algebraic independence over $\mathbb C(t)$ is equivalent to $\mathbb C$-linear
  independence of every finite family of distinct monomials in $t_1,t_2$ and the
  $\partial^\gamma f$.
- For each such family choose a nonzero finite minor at $u_*$.
- That minor is a polynomial in finitely many Taylor coefficients of $f_u$. These are
  real-analytic on the connected set $D$ and continuous at $u_*$ (§1, Han–Marcus; $\sigma$ has
  zero $p_G$-component). So the minor is not identically zero on $D$, and it is nonzero on an
  open dense set.
- Intersecting over the countably many families and all $N$ gives the residual set
  $\mathcal R$.

*No PDE.* Suppose a germ $f$ of two variables satisfies one nonzero algebraic PDE. Then its
differential transcendence degree is $0$. By Kolchin's theorem the dimension polynomial
$\omega(N)$ has degree $\le1$, so $\omega(N)=O(N)$. This contradicts the quadratic lower bound.
$\square$

### §4. Proof of Claim 5 (Ostrowski count, arbitrary unary functions)

Suppose $C$ equals $E\in\mathcal E_1$ near $u_0\in D$. Every germ in $E$'s construction tower
is analytic on a ball $B\ni u_0$. The set $B'$ of points of $B$ where:
- every divisor used is nonzero,
- every leading coefficient of an adjoining polynomial is nonzero,

is open and dense in $B$, and the unary steps stay regular near $u_0$. Pick
$u\in\mathcal R\cap B'$ near $u_0$; this is possible because residual sets meet every nonempty
open set.

Restrict the tower along the surface $t\mapsto u+\sigma(3/4+t_1,1+t_2)-u_*$, with $K=\mathbb C(t)$.
The coordinates become elements of $K$. By induction, if the tower has $\ell$ unary steps then
$$\operatorname{trdeg}_KK\big(J_N(\text{all restricted germs})\big)\le\ell(N+1).$$
- *Field operations* add nothing.
- *Unary steps* $h\circ g$: by Faà di Bruno, $J_N(h\circ g)\subset K(J_N(g),h^{(k)}(g):k\le N)$.
  This adds at most $N+1$.
- *Algebraic steps* add nothing:
  - The restricted polynomial has a leading coefficient that is nonzero at $t=0$, so it is
    not the zero polynomial, and the restricted root $\tilde\theta$ is algebraic over the field
    $L_0$ of earlier restricted germs.
  - Its minimal polynomial $m$ over $L_0$ is separable (characteristic $0$), so
    $m'(\tilde\theta)\ne0$ in the field of meromorphic germs.
  - Then $\partial\tilde\theta=-m^{\partial}(\tilde\theta)/m'(\tilde\theta)$, where
    $m^{\partial}$ is $m$ with its coefficients differentiated.
  - Inductively $J_N(\tilde\theta)\subset K(J_N(\text{coefficients}),\tilde\theta)$, which is
    algebraic over $K(J_N(\text{earlier germs}))$.

The final restricted germ is $1-f_u/\ln2$. So $\binom N2-2\le\ell(N+1)$ for all $N$, which is
false for large $N$. $\square$

The class of Claim 2 is contained in $\mathcal E_1$, so Claim 2 follows without ADH. ADH is
still needed for the attempt's Claim 1, which is a statement about one-variable restrictions
and does not follow from Claims 3–5.

### §5. Sketch for Claim 6 (binary DA steps)

For a step $H(g_1,g_2)$ with $H$ DA, the chain rule puts $J_N(H(\tilde g_1,\tilde g_2))$ inside
$K\big(J_N(\tilde g_1),J_N(\tilde g_2),(\partial^\gamma H)(\tilde g)\big)$ with $|\gamma|\le N$.

By Kolchin, $\omega_H(N)=\operatorname{trdeg}_{\mathbb C(v)}\mathbb C(v)(J_N H)=O(N)$. Relations
persist under the substitution $v=\tilde g(t)$:
- Let $Q(v,Y)$ be a relation whose $Y$-coefficients all vanish on the image germ $\Gamma$ of
  $\tilde g$.
- If $\Gamma$ is not contained in an algebraic curve, then $Q=0$.
- If $\Gamma\subset\{\ell=0\}$ with $\ell$ irreducible, then $\ell$ divides every coefficient.
  Then $Q/\ell$ is again a relation, because it vanishes off $\{\ell=0\}$. Iterating gives a
  relation that stays nontrivial after substitution.
- A point image is constant.

So each binary step adds $O(N)$ and the count of §4 still contradicts $\binom N2-2$. This is
labelled a sketch because the use of Kolchin's dimension polynomial and the persistence step
have not been written out in full or checked by a second reader.

## Verification

**Code.** `code/referee_transcendence_check.py`, run with
`python3 referee_transcendence_check.py` (numpy only, under 1 s). The output ends with
`ALL CHECKS PASS`.

1. **Exact (Fraction).**
   - $R(1)=(7/20,1/15,0,5/14)$, $\operatorname{tr}M=5/4$, $\det M=3/8$.
   - $w_n=A\lambda^n(1+zq^n)$ against $e_B^\top M^nPe_B(1-d)$ for $n\le60$, at
     $z\in\{1,11/10,9/10\}$.
   - $\sum nw_n=A(12+2z)$ and $r=b(1-d)/(b+g)=1/(1+\sum nw_n)$, with $r=3/10$ at $z=1$.
2. **Exact, surface $\sigma$.** $w_n=\alpha(\lambda^n+z\mu^n)$ for $n\le40$ and the domain
   constraints, at 12 rational $(\lambda,z)$.
3. **Face entropy rate.** At $R(1)$ the renewal value is $\bar H=0.608940187224574$ nats. The
   Mushkin–Bar-David sandwich at $n=20$, by exhaustive enumeration of $2^{20}$ words, is
   $[0.608940187185149,\ 0.608940187228153]$. So $C(R(1))\approx0.1214850117$ bits.
4. **Interior continuity.** At $R(1)+(0,0,p_G,0)$ for $p_G=10^{-2},10^{-3},10^{-4}$, the
   sandwich midpoint minus the face value is $1.582\times10^{-3}$, $1.599\times10^{-4}$ and
   $1.601\times10^{-5}$: linear in $p_G$.
5. **Decomposition and $q$-difference identity.** Residuals are $\le2.2\times10^{-16}$, and the
   finite-difference $F''-L$ is about $3\times10^{-8}$.
6. **$\Psi$.** The direct sum agrees with its $z$-expansion to $10^{-15}$.
7. **Exact finite certificate for Claim 3.** No polynomial relation
   $P(c,z,J_2\Psi)=0$ exists with degree $\le2$ in $J_2\Psi$ and degree $\le2$ in $(c,z)$:
   168 unknowns, 528 Taylor equations, full rank modulo $p=1000003$, hence over $\mathbb Q$.
   As a negative control, $1/((1-c)(1-z))$ gives rank 50.

What the computations do not establish: they check formulas and a finite window. They are not
proofs of the infinite statements, which rest on §§1–4.

**Assessment for a manuscript.**
- **Correctness.** I could not break the attempt's Claims 1–2.
- **Novelty.** No closed-form-exclusion or hypertranscendence result for Gilbert–Elliott
  capacity or HMM entropy rates appears in the sources checked (see References).
- **Significance and depth.**
  - The GE result alone is thin. Its tools are standard: the renewal face, Han–Marcus
    analyticity, a $q$-difference or Lambert-series pole argument, and Baire plus Ostrowski.
  - Its excluded class does not include special values or functions of three or more varying
    arguments, such as ${}_2F_1$ with varying parameters.
  - It reads best as a second section of one paper with the HMM high-noise result in
    `attempts/hidden-markov-entropy-rate/`. Both use the same linearisation and Ostrowski
    counting, through two different pole mechanisms: cyclotomic poles at high noise, and
    geometric $q^{-k}$ poles on the renewal face.
  - Merged, the paper is plausibly a Note to borderline Full Paper.
- **Formalization.** The ADH-free route of Claims 3–5 is much easier to formalize than
  citing ADH. The Lean gate also needs Han–Marcus analyticity, which is the largest piece.
- **Labelling.** I recommend relabelling the attempt from `full-solution-claim` to
  `partial-result`. It meets the literal "class exclusion" disjunct, but the problem names
  "standard special functions", most of which are not univariate DA functions (Gamma) or not
  univariate at all.

## Dead ends

- **One-variable restriction without ADH.** I tried the elementary pole linearisation on
  the attempt's one-parameter curve. With only $z$ varying, $L$ has infinitely many poles,
  but a single variable gives no coefficient family carrying new poles. As the attempt itself
  notes, infinitely many poles alone exclude only linear ODEs. So the one-variable Claim 1
  really needs the ADH difference-Galois input; the two-variable route is used instead for
  the class exclusion.
- **Three face parameters, for ternary DA steps.** Letting $q$ vary as well gives
  $\Psi(c,q,z)=\sum_k(-z)^k/(1-cq^k)$, whose coefficients have poles along the curves
  $cq^k=1$. The linearisation then needs the top-order symbol
  $\sum_{i+j=r}Q_{ij}(c,q,m)\,q^{mi}(mcq^{m-1})^j$ to be nonzero on $\{cq^m=1\}$ for infinitely
  many $m$. I did not complete that asymptotic argument, so functions of three built-up
  arguments are not excluded.
- **Four-variable PDE.** Claim 8 records why the surface results do not exclude an algebraic
  PDE in all of $(b,g,p_G,p_B)$.

## References

- Prior attempts:
  - `attempts/gilbert-elliott-channel-capacity/2026-12-12-codex-new-r1-d.md` (checked;
    confirmed).
  - `attempts/hidden-markov-entropy-rate/2026-12-12-codex-new-r1-b.md` and
    `2026-12-12-claude-opus-5-5-check-differential-obstruction.md` (method source for the
    linearisation and the Ostrowski/Kolchin counting).
- M. Mushkin and I. Bar-David, "Capacity and coding for the Gilbert–Elliott channels," IEEE
  Trans. Inf. Theory 35(6):1277–1290, 1989 (MIT 6.441 reading copy). Read p. 1277 footnote
  (indecomposability), p. 1281 (2.28), Prop. 4 (2.29).
- G. Han and B. Marcus, "Analyticity of entropy rate of hidden Markov chains," IEEE Trans. Inf.
  Theory 52(12), 2006. Read arXiv math/0507235v4: Theorem 1.1 (conditions 1–2) and
  Example 4.1.
- B. Adamczewski, T. Dreyfus and C. Hardouin, "Hypertranscendence and linear difference
  equations," J. Amer. Math. Soc. 34(2):475–503, 2021. Read the journal version (author copy),
  §1.1, Case Q, Theorem 1.2, Remark 1.4.
- E. R. Kolchin, *Differential Algebra and Algebraic Groups*, Academic Press, 1973, Ch. II
  (differential dimension polynomial). Cited from the sibling check, not re-read here.
- A. Ostrowski, "Über Dirichletsche Reihen und algebraische Differentialgleichungen," Math. Z.
  8 (1920). Superposition counting, via the sibling attempts.

**Novelty check.** Web searches:
- "Gilbert-Elliott channel capacity closed form transcendental differentially algebraic OR
  hypertranscendental entropy rate";
- "entropy rate hidden Markov process no closed form proof transcendence algebraic
  differential equation renewal Gilbert channel series";
- "Gilbert burst-noise channel capacity series Lambert q-series hypertranscendence".

The hits were:
- Mushkin–Bar-David;
- the 2024 Han–Guillén i Fàbregas mismatched-decoding GE paper (IZS 2024), which notes that no
  single-letter closed form is known;
- Jurgens–Crutchfield (arXiv 2008.12886), with an informal "no closed form" discussion;
- Han–Marcus;
- Pfister's high-noise derivatives (arXiv 1001.1214);
- the HMM Rényi-entropy paper (arXiv 1709.09699);
- a Queen's University GE/QBC modelling paper stating that no closed form is known.

I read only the search snippets for the IZS 2024 and Queen's University papers, not the full
texts. I did not open Jurgens–Crutchfield or the Rényi-entropy paper myself; for these I rely
on the search snippets and the sibling HMM check.

None proves an exclusion theorem for a class of formulas, or a hypertranscendence statement
for GE capacity or HMM entropy rates. I make no priority claim beyond the attempt's. The
two-variable strengthening (Claims 3–6) is new relative to those sources as far as I could
determine. The pole argument for $\Psi$ is a routine adaptation of the sibling HMM
linearisation.
