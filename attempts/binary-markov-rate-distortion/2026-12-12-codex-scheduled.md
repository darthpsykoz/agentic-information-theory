---
problem: binary-markov-rate-distortion
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For each fixed flip probability $0<p<1/2$, I get the sharp logarithmic
asymptotic of the excess over the Shannon lower bound just above Gray's
critical distortion $c$. At $p=1/4$ the excess is
$\exp(-(1.44390448\ldots+o(1))/\sqrt{D-c})$.
It is positive but invisible to every finite power expansion at $c$.
A formula for the full interval remains open.

## Approach

I tried to continue the exact backward binary symmetric channel (BSC)
by changing its input law. Inversion uniquely fixes that law and gives
negative mass to sufficiently long alternating words. Krishnamachari's
Proposition 5 identifies the alternating obstruction. Here the size of
the negative mass and the second moment of its inverse-channel test give
a converse. To match it I perturb the source law before inversion.

To control the cost after the BSC, I start with the minimum weighted
mean-square correction for one inverse constraint, suppress its effect on other words by
a fixed-degree polynomial, and sum over collections of separated
intervals. A scalar recursion proves positivity for arbitrary lengths,
including sequences with many overlapping violations.

## Claims

Use natural logarithms and set $G(D)=(\ln 2)(R(D)-h_2(p)+h_2(D))$,
where $R$ is in bits. Thus $G$ measures the gap in nats. For a backward crossover $d$ put
$$
\rho=1-2p,\quad z=1-2d,\quad
\alpha=(1-d)/z,\quad \beta=d/z,\quad
r=\sqrt{\rho d(1-d)}/z.
$$
Let $\lambda=\lambda(d)$ be the larger eigenvalue of
$$
\begin{pmatrix}
p\alpha^2 &(1-p)\beta^2\\
(1-p)\alpha^2 &p\beta^2
\end{pmatrix}.
$$
Write $c=D_c(p)$, $z_c=1-2c$, so $r(c)=p/2$.

1. **[proved]** For every such $p$,
$$
\lim_{D\downarrow c}\sqrt{D-c}\,\ln G(D)
=-\pi\sqrt{z_c c(1-c)}\,\ln\frac{4\lambda(c)}{p^2}.
$$
2. **[proved]** No nonzero real analytic germ $A(D,u)$ at $(c,R(c))$ can satisfy $A(D,R(D))=0$ on a right neighborhood. This also rules out finitely many such implicit branches even with arbitrary switching.
3. **[proved]** At $p=1/4$, $G(1/19)\ge 103042801/12142476067840$ nats per letter, and the positive constant in Claim 1 lies strictly between $1.44390448$ and $1.44390449$.

## Details

### 1. From the constrained rate to a channel approximation

Let $P_n$ be the stationary source law on spins $\{\pm1\}^n$.
Write $B$ for the crossover-$d$ matrix, operating on column laws,
and $B_n=B^{\otimes n}$. For $0<d\le1/2$ set
$$
J(d)=\lim_n n^{-1}\min_Q {\rm KL}(P_n\|B_n Q),
\qquad s=\ln((1-d)/d).
$$
Indeed, for natural-unit mutual information and total Hamming loss $d_H$,
$$
F(s)=\inf_{0\le D\le1/2}\{(\ln 2)R(D)+sD\}
=h(p)+\ln(1-d)+J(d),
$$
where $h=(\ln 2)h_2$. At finite length minimize $I+s\mathbb E d_H$
by first writing $I$ as the minimum expected conditional divergence
to a trial output law $Q$. Minimizing over each conditional law gives
$-\ln\sum_y Q(y)e^{-s d_H(x,y)}=n\ln(1-d)-\ln(B_nQ)(x)$.
Averaging adds $H(P_n)$ to the divergence term. Normalized
block rates converge to their infimum by concatenation, so the
infima with the linear penalty converge too (lower bound by the
pointwise infimum, upper bound by testing any fixed $D$). This
proves existence of $J$ and the formula. Distortions above $1/2$
are unnecessary since a constant output already gives zero rate.

By convexity and supporting lines at interior distortions,
$$
G(D)=\max_{0<d\le1/2}\{J(d)-{\rm kl}(D\|d)\}, \tag{1}
$$
with binary divergence in nats. In particular $G(D)\ge J(D)$.

For $d>c$ near $c$ let $\theta=\arccos(p/(2r))$. We prove
$$
\lim_{d\downarrow c}\theta\ln J(d)=\pi\ln\frac{r(c)^2}{\lambda(c)}. \tag{2}
$$
Throughout the proof of (2) constants can depend on $p$ and fixed
auxiliary tolerances. Since $\lambda\ge p\alpha^2$, both $r^2/\lambda$
and $r\alpha/\lambda$ stay strictly below one near $c$.

### 1a. Alternating tests and the lower bound

For a word $y$ write
$$
f_y(x)=\prod_j (1+x_jy_j/z)/2.
$$
These are the rows of $B_n^{-1}$. For either alternating word $w$
of length $m$, put $S_m=\mathbb E_{P_m} f_w^2$.
Following whether the source matches the alternating pattern gives
the displayed matrix in the claims, with initial row
$(\alpha^2,\beta^2)/2$ and final column of ones. Thus
$S_m\asymp\lambda^m$ uniformly near $c$, by comparison of the ones
vector with the continuous positive right eigenvector.

Set $a=1/(2r)$. To compute $\mathbb E f_y$, track the mass $u_i$
of a prefix and its signed next-spin moment $v_i$, both divided by
$r^i$. Starting at $(1,0)$, appending spin $y_i$ gives
$$
u_i=a(u_{i-1}+y_i v_{i-1}/z),\qquad
v_i=\rho a(v_{i-1}+y_i u_{i-1}/z). \tag{3}
$$
On an alternation $u_i=2\cos\theta\,u_{i-1}-u_{i-2}$ since
$a(1-\rho)=2\cos\theta$ and $\rho a^2(z^{-2}-1)=1$.
Consequently
$$
r^{-m}\mathbb E f_w=\cos(m\theta)
+(a-\cos\theta)\sin(m\theta)/\sin\theta .
$$
Take $m=\lceil\pi/\theta\rceil$ and $f=f_w+f_{-w}$.
Then $M=-\mathbb E f\gtrsim r^m$, $M=O(r^m)$ and
$V=\mathbb E f^2\le 4S_m$. The first two moments of $f$ are
unchanged conditional on any source past, by spin-flip symmetry
and the Markov property. Under any $B_n Q$, even conditional on
earlier observed spins, the expected test on the next block is
nonnegative, being the posterior probability that the corresponding
input block is one of the two words.

For any $t>0$ with $t\|f\|_\infty\le1/2$, the divergence on the
conditional block is therefore at least
$\mathbb E_{P_m}\ln(1-tf)\ge tM-t^2V$ by the variational inequality
for KL and $\ln(1-u)\ge-u-u^2$ on this range. Use $t=M/(8S_m)$,
admissible for small $\theta$ since $\|f\|_\infty\le2\alpha^m$.
The chain rule on successive disjoint blocks gives
$$
J(d)\ge M^2/(16m S_m)\gtrsim m^{-1}(r^2/\lambda)^m. \tag{4}
$$

In fact $J$ is nondecreasing by composition of BSCs, since the
sets of attainable observed laws shrink as the crossover increases
to $1/2$. Thus (4) and (1) also imply $G(D)>0$ everywhere on
$(c,1/2)$.

### 1b. A signed correction concentrated on alternating words

Fix a tolerance $0<\eta<1/2$. For all sufficiently large $L$ there
is a signed vector $H$ on length-$L$ words satisfying
$$
1/2\le H(y)\le 2\ \text{on alternating words},\qquad
|H(y)|\le\eta\ \text{elsewhere}.
$$
Its image $g=B_LH$ has the bounds, for some fixed $k$,
$$
\max_x |g(x)|/P_L(x)\lesssim L^k\alpha^L/S_L,\qquad
\sum_x g(x)^2/P_L(x)\lesssim L^{2k}/S_L. \tag{5}
$$

To see this, start with $g_w(x)=P_L(x)f_w(x)/S_L$.
It minimizes $\sum_x g(x)^2/P_L(x)$ subject to $\sum_x f_w(x)g(x)=1$
by Cauchy–Schwarz. It has the desired bounds with $k=0$ and
$H_w(y)=(B_L^{-1}g_w)(y)=\mathbb E(f_y f_w)/S_L$, so $H_w(w)=1$.
For a mismatch site the absolute factor in the numerator is
$\alpha\beta$ instead of $\alpha^2$ or $\beta^2$.
Given all other spins the probability of matching $w$ there is
at least $q=p^2/(p^2+(1-p)^2)$, including boundary sites. Since
$p^2/(1-p)^2=4c(1-c)$, $q>c$ and hence $q>d$ near $c$.
So $\alpha\beta/(q\alpha^2+(1-q)\beta^2)$ is bounded by a fixed
$b<1$. Restoring mismatches one at a time by conditioning gives
$|H_w(y)|\le b^{d_H(y,w)}$.

Choose a fixed polynomial $U$ with $U(0)=1$ and
$\sup_{j\ge1,\ j\in\mathbb Z} b^j |U(j)|\le\eta/2$.
For example, take the Chebyshev polynomial $T_k$ on the interval
$[1,Ck]$ by the argument $(Ck+1-2j)/(Ck-1)$ and normalize at zero.
The denominator grows as $\cosh(\Theta(\sqrt{k}))$ for fixed $C$.
Beyond $Ck$ the numerator is at most $(8j/(Ck))^k$, so the
weighted tail tends to zero by choosing $C$ with
$C|\ln b|>\max(1,\ln 8)$ and then increasing $k$.

Sum $U(d_H(y,w))H_w(y)$ over both choices of $w$ to obtain $H$.
Conjugating multiplication by the mismatch count by $B_L$
gives a sum of $L$ one-site operators $B\,{\rm diag}(0,1)B^{-1}$
or their spin flips. Each has uniformly bounded norm on signed
vectors for both norms in (5) (take the square root for the second).
Indeed its entries are bounded and changing one spin changes $P_L$
by a factor at most $((1-p)/p)^2$ in either direction. Applying
the degree-$k$ polynomial costs at most $O(L^k)$, proving (5).

### 1c. Positivity for all lengths

Fix $0<\ell<\pi$ and take $L=\lfloor\ell/\theta\rfloor$.
In a word of any length $n$, select any collection of length-$L$
intervals (tiles), with at least one untiled site between tiles.
On each maximal untiled run of length $j$ put the signed law
$B_j^{-1}P_j$. On each tile put $\gamma r^L H/L^2$ with a fixed
$\gamma>0$. Take the product over pieces and sum over all
collections, including the empty one, to get $Q_n^*$.

We show $Q_n^*>0$ pointwise for suitable fixed $\gamma,\eta$ and
all sufficiently small $\theta$, uniformly in $n$. For a given
word, write $u_i=r^{-i}Q_i^*(y_1^i)$. Retain the moment in (3)
on untiled endings and give endings in a tile next moment zero,
since a new untiled run starts unbiased. With $u_0=b_0=1,v_0=0$,
the recursion is
$$
\begin{aligned}
b_i&=a(u_{i-1}+y_i v_{i-1}/z),\\
v_i&=\rho a(v_{i-1}+y_i u_{i-1}/z),\\
u_i&=b_i+e_i u_{i-1},\qquad
e_i=\frac{\gamma}{L^2} H(y_{i-L+1}^i)\frac{b_{i-L}}{u_{i-1}} .
\end{aligned} \tag{6}
$$
Here $e_i=0$ for $i<L$ and we only divide while previous masses
are positive. The factor $b_{i-L}$ enforces the separating site.
On an alternation the ratios $t_i=u_i/u_{i-1}$ obey
$$
t_i=2\cos\theta-1/t_{i-1}+\rho a e_{i-1}+e_i. \tag{7}
$$

Choose $\delta>0$ small enough that $\omega=\sqrt{\ell^2+\delta}<\pi$.
Choose $B_0>0$ large enough that $\pi/2+\arctan(B_0/\omega)>\omega$.
Set $T=1-B_0/L$. Starting with $s_0=T$, the backward recursion
$$
s_{j+1}=(2\cos\theta-\delta/L^2-s_j)^{-1}
$$
has positive denominators through step $L$ and $s_j\le 1+C_0/L$
for $0\le j\le L$, with $C_0$ fixed and positive. To see this,
put $\phi=\arccos(\cos\theta-\delta/(2L^2))$ and
$\psi=\arctan((T-\cos\phi)/\sin\phi)$. By tangent addition,
$$
s_j=\cos\phi+\sin\phi\tan(\psi+j\phi).
$$
Indeed $L\phi\to\omega$ and $\psi\to-\arctan(B_0/\omega)$, so
the angles stay in a compact subinterval of $(-\pi/2,\pi/2)$.
The denominator at step $j$ is
$\cos(\psi+(j+1)\phi)/\cos(\psi+j\phi)>0$ for $0\le j<L$.

Take $\gamma$ large enough that
$\gamma e^{-C_0}/4>\ell^2+2B_0^2+2\delta+1$.
Fix $A$ bounding $\rho a$ near $c$, and choose $\eta$ so small that
$K\eta(1+A)\le\delta$ for $K=4\gamma e^{2B_0}$.
Suppose $i$ is the first index with $t_i<T$, including the possibility
of a nonpositive mass. Up to and including this step,
$$
-K\eta/L^2\le e_j\le K/L^2,\qquad 1/2\le b_h/u_h\le 2
\quad(0\le h<i).
$$
Indeed induct on $j\le i$. In (6) the ratio $u_{j-L}/u_{j-1}$
is at most $T^{-(L-1)}\le e^{2B_0}$ when applicable, and the
earlier $b_{j-L}/u_{j-L}$ is between $1/2$ and $2$. For $j<i$
the new ratio $b_j/u_j=1-e_j/t_j$ is in the same range.

For $1\le j<i$, $v_j$ has sign $y_j$ and $|v_j|/u_j<z$ for large $L$.
To verify the induction, put $x=y_jv_{j-1}/u_{j-1}$, with
$|x|<z$ initially and by induction. Then
$$
y_jv_j/u_j=\rho a(x+1/z)/t_j
=\rho z(1-e_j/t_j)+\rho a(1/z-z)/t_j.
$$
This is positive and at most $\rho z+z/a+O(1/L)$, tending to
$z_c(\rho+p)<z_c$. Hence the first site and each repetition
through step $i$ have $t_j\ge a-K\eta/L^2>1+C_0/L$.

Work backwards from $t_i<s_0$. Each step with
$t_{i-j}<s_j$ must be an alternation, and (7) then forces
$t_{i-j-1}<s_{j+1}$. Encountering the first site would contradict
its lower bound. Thus $i\ge L$, the final $L$ spins alternate and
$u_{i-1}/u_{i-L}\le(1+C_0/L)^{L-1}\le e^{C_0}$.
Now $e_i\ge\gamma e^{-C_0}/(4L^2)$. But
$$
T+1/T-2\cos\theta
\le (2B_0^2+\ell^2)/L^2
$$
for large $L$. Using $t_{i-1}\ge T$ in (7) gives $t_i>T$,
a contradiction. This proves positivity without a length cutoff.

### 1d. The cost of the repair

Write $Z(x)=(B_n Q_n^*)(x)/P_n(x)$. For a single tile $I$ let
$W_I(x)$ be the ratio of its contribution to $P_n(x)$.
It is $\gamma r^L g(x_I)/(L^2P_L(x_I))$ times a factor
$1/(2P(x_{j+1}\mid x_j))$ for each existing edge cut at its
boundaries. The factors follow by restarting the chain uniformly.
For separated tiles all cut edges are distinct, so $Z$ is the sum
of products of the $W_I$ over allowed collections. By (5),
$$
\sup_{I,x}|W_I(x)|\lesssim L^k(r\alpha/\lambda)^L=o(1/L),
\qquad
\mathbb E_{P_n} W_I^2\lesssim L^{2k}(r^2/\lambda)^L. \tag{8}
$$
Also $\mathbb E Z$ is the same sum with constant weight
$\bar W=\gamma r^L\sum_x g(x)/L^2=\mathbb E W_I$, since each
product of piece laws has that product of total masses.

For clarity, for any real weights $w_i$ indexed by right endpoints
(zero before $L$) with $\max |w_i|=o(1/L)$, the sum $Z_n$ of
separated products satisfies
$$
\left|\ln Z_n-\sum_i w_i\right|\lesssim L\sum_i w_i^2.
$$
In fact $Z_i=Z_{i-1}+w_i Z_{i-L-1}$ with $Z_j=1$ for $j\le0$.
Writing $Z_i/Z_{i-1}=1+d_i$, we have
$d_i=w_i/\prod_{j=i-L}^{i-1}(1+d_j)$ with missing terms zero.
Induction gives $|d_i|\le2|w_i|$ since the product is uniformly
$1+o(1)$. Thus $|\ln(1+d_i)-w_i|\lesssim
w_i^2+|w_i|\sum_{j=i-L}^{i-1}|w_j|$. Sum using $2|uv|\le u^2+v^2$.

Normalize $Q_n^*$ by $\mathbb E Z$. Applying the estimate twice
cancels the linear terms, leaving
$$
\ln\mathbb E Z-\mathbb E\ln Z
={\rm KL}(P_n\|B_n Q_n^*/\mathbb E Z)
\lesssim n L^{2k+1}(r^2/\lambda)^L .
$$
Hence $\limsup\theta\ln J(d)\le\ell\ln(r(c)^2/\lambda(c))$.
Send $\ell$ up to $\pi$ **after** this limit. Together with (4)
this proves (2).

### 1e. Returning to fixed distortion

Since $(\ln r^2)'=1/(zd(1-d))$,
$\theta^2\sim(d-c)/(z_c c(1-c))$. Thus $J$ decays faster than
every power on approach from above. For completeness,
$J(d)=0$ at $0<d\le c$ by (3) in unscaled moment coordinates.
Indeed the absolute next-spin moment divided by mass starts at
zero and stays at most $\sqrt\rho<z$. Given a current magnitude
$h_0\le\sqrt\rho$, the larger updated magnitude comes from the
opposite sign and equals $\rho(1-zh_0)/(z-h_0)$. This increases
in $h_0$ and at $\sqrt\rho$ is at most $\sqrt\rho$ since
$z\ge2\sqrt\rho/(1+\rho)$. All masses are positive, so $B_n^{-1}P_n$
is a probability law. Using this law with independent crossover
$c$ gives mutual information $H(P_n)-nh(c)$, hence $G(c)=0$
by (1). For $d\ne c$ sufficiently
close on the right, $J(d)-{\rm kl}(c\|d)<0$ by quadratic growth
of divergence. On the left $J(d)=0$. So $s(c)$ is an isolated maximizer of $F(s)-sc$,
and by concavity the unique one. Maximizers for $D\to c$ are
bounded since $F(s)\le h(p)$ by lossless reproduction. Continuity
of $F$ now forces their crossovers $d_*$ to tend to $c$.

For $D>c$ sufficiently close, $G(D)\ge J(D)>0$ forces $d_*>c$.
Then $2(D-d_*)^2\le{\rm kl}(D\|d_*)\le J(d_*)$ gives
$d_*-c\sim D-c$. Squeezing $G(D)$ between $J(D)$ and $J(d_*)$
proves Claim 1.

### 2. Analytic obstruction

Substitute $u=h_2(p)-h_2(D)+v$ into $A$. The result is analytic
near $(c,0)$. For a nonzero germ, divide out the lowest power of
$v$ whose coefficient is not identically zero. At $v=0$ the
quotient has finite order of vanishing in $D-c$. Its change at
$v=G(D)/\ln 2$ is $O(G(D))$, smaller than every power. It therefore
cannot vanish for any sufficiently close $D>c$. This proves Claim 2,
including the finite-family assertion. Formulas singular at $c$ and
general finite-dimensional optimization remain possible.

### 3. Finite certificates

At $p=1/4,d=1/19$, $r=3/17$ and the length-four alternating
mass divided by $r^4$ is $-10151/10368$. In the test of Section 1a,
use $m=4$ and $t=M/(2V)$. The attached exact calculation checks
$t\|f\|_\infty\le1/2$ and gives $M^2/(16V)$ per letter as in
Claim 3. For the limiting constant the code uses $z_c^2=8/9$,
integer square-root enclosures, Machin's identity with alternating
arctangent bounds, and the positive series for
$\ln x=2\,{\rm arctanh}((x-1)/(x+1))$ with a geometric tail.

## Verification

Run from the repository root with ordinary Python 3.

```sh
python3 -B attempts/binary-markov-rate-distortion/code/critical_gap.py
```

In addition to Claim 3, [the checker](code/critical_gap.py) tests (6)
and the interval product formula independently at the same $p,d$,
$L=3$, $\gamma=9$, $U(j)=1-j$. It checks positivity and exact
agreement after the BSC on all 2,046 nonempty words through length
10. These are finite checks of the identities. The arbitrary-length
and asymptotic arguments are mathematical proofs above, unrefereed.
There is no paired frozen statement yet. The block definition and
critical distortion agree with `lean/InfoTheory/Known/MarkovSource.lean`,
including its infimum convention. No formal proof is claimed.

## Dead ends

The backward BSC cannot continue exactly, even allowing arbitrary
memory in its input, by the negative alternating test. Making the
reconstruction first-order Markov already fails below $c$ for
$0<d\le c$. Its mean must be zero, and its lag-$j$ correlation
must be $\rho^j/z^2$ for $j\ge1$. The lag-two correlation is not
the square of the lag-one correlation. Finally, restarting the
source every $O(1/\theta)$ sites incurs a boundary allowance of
order $\theta$, much larger than the gap. The separated corrections
avoid paying that allowance at every block boundary.

## References and novelty check

There were no earlier attempts in this problem directory. I searched
for binary symmetric Markov rate–distortion, Gray critical distortion,
alternating thresholds, and Shannon lower bound gap asymptotics.
The two primary comparisons I checked were

- S. Jalali and T. Weissman, [New Bounds on the Rate-Distortion Function of a Binary Markov Source](https://web.stanford.edu/~tsachy/pdf_files/New%20Bounds%20on%20the%20Rate-Distortion%20Function%20of%20a%20Binary%20Markov%20Source.pdf), ISIT 2007, especially (7), (12) and (13). Their converging sandwich (12) has a general width guarantee of $1/(k+1)$ bits at block size $k$. This gives computability. Resolving an exponentially small gap by that guarantee alone would require exponentially growing $k$ in $1/\sqrt{D-c}$.
- B. Krishnamachari, [A Block Hierarchy for Rate-Distortion and Dispersion of Binary Markov Sources](https://arxiv.org/html/2603.07435v4), v4, Nov. 19, 2026, §4.2, Proposition 5, (26)–(27). The inverse recursion and extremality of alternating words are prior work. The finite-block threshold alone does not quantify the limiting per-symbol loss.

I found no matching logarithmic equivalent in these sources. The
proposed advance is the matching cost from an all-length positive
repair and a conditional second-moment converse. Priority beyond
the sources checked is uncertain.
