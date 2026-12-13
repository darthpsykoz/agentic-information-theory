---
problem: binary-markov-rate-distortion
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain the quadratic and cubic terms of the binary symmetric Markov
rate–distortion function at zero rate. The cubic term forces a triangular
correlation profile in near-optimal reproductions. In particular, even
allowing transition probabilities to vary with distortion, a bounded
number of hidden Markov states cannot attain this expansion.

## Approach

I tried to parametrize the optimum above Gray's threshold by a reproduction
process with fixed finite memory. At high distortion there is a conflict.
Long stretches of constant sign exploit source persistence, but reproductions
that stay correlated too long lose rate efficiency. A quadratic test in
the converse prices the entire reproduction autocorrelation sequence.
The resulting tradeoff is sharp to cubic order. A random offset for a
grid of independently signed cells realizes the required correlations.

The earlier [critical-gap attempt](2026-12-12-codex-scheduled.md) studies
the other endpoint. I use the same block duality, independently derived
below. None of its gap estimates are needed here.

## Claims

Use spins $X_i,Y_i\in\{-1,1\}$ for source and reproduction. Fix
$0<p<1/2$ and write
$$
\rho=1-2p,\quad \chi=\frac{1+\rho}{1-\rho},\quad
A=\sum_{k\ge1}k\rho^k=\frac{\rho}{(1-\rho)^2},\quad
b=\frac{\sqrt{6A}}{\chi},\quad \kappa=\frac{\chi^2 b}{3}.
$$
Set $u=1-2D$, $r(u)=(\ln 2)R((1-u)/2)$ in nats, and take $u\downarrow0$.
Subscripts on asymptotic notation indicate dependence on the fixed $p$.

1. **[proved]** The expansion is
$$
r(u)=\frac{u^2}{2\chi}+\frac{\kappa}{\chi^3}u^3+O_p(u^{10/3}).
$$
In particular, at $p=1/4$ it is $u^2/6+(2\sqrt3/27)u^3+O(u^{10/3})$.

2. **[proved]** Put $t=u/\chi$, $N=\lceil t^{-4/3}\rceil$, $L=\lfloor b/t\rfloor$.
For any block channel of length $n\ge N$
with average distortion at most $D$, define
$$
C_k=\frac1n\sum_{i=1}^{n-k}\mathbb E Y_iY_{i+k},\qquad
c_k=(1-k/L)_+,\qquad \Delta=I(X^n;Y^n)/n-r(u)
$$
with empty sums zero and information in nats. Then
$$
\frac1L\sum_{k=1}^{2L}(C_k-c_k)^2
\le O_p(1)\left(\frac{\Delta}{u^3}+u^{1/3}\right).
\tag{1}
$$
For $\Delta=o(u^3)$ the maximum absolute difference on these lags also tends to zero.

3. **[proved]** Under the conditions of Claim 2, suppose $Y^n$ has a time-homogeneous $m$-state hidden Markov law.
Allow an arbitrary initial law and conditionally independent emissions
with a fixed distribution for each state. Then
$$
m^{-3}\le O_p(1)\left(\frac{\Delta}{u^3}+u^{1/3}\right).
$$
Hence $O(u^{10/3})$ excess requires $m=\Omega_p(u^{-1/9})$.
This concerns the actual marginal of $Y^n$. It does not rule out
a general finite-dimensional formula for $R(D)$.

## Details

### 1. Block duality and moment estimates

Define
$$
P_n(t)=\max_{Y^n|X^n}\frac{t\mathbb E(X^n\cdot Y^n)-I(X^n;Y^n)}n
=\max_Q\frac1n\mathbb E_X\log\mathbb E_{Y\sim Q} e^{t X^n\cdot Y},
$$
where the inner expectation on the right uses a trial law independent
of the source. Indeed $I$ minimizes the expected conditional divergence
to $Q$, and optimization over the conditional law for each input gives
the log sum by exponential tilting. All logs below are natural.

Concatenating channels independently given their source blocks makes
mutual information subadditive by output entropy subadditivity. Thus
$P(t)=\lim_n P_n(t)=\sup_n P_n(t)$ and the normalized constrained
rates converge to their infimum. For $t\ge0$,
$P(t)=\sup_{0\le u\le1}(tu-r(u))$ by interchanging suprema
(negative correlations cannot improve on zero). The constrained rates
are convex and nondecreasing in $u$, hence so is their limit. Supporting
lines give $r(u)=\sup_{t\ge0}(tu-P(t))$ in the interior.

We will show
$$
P(t)=\chi t^2/2-\kappa t^3+O_p(t^{10/3}). \tag{2}
$$
In this proof $t$ is free and positive, $N,L$ are defined from it as
above, and constants may depend on fixed $p$. Use a block of size
$N\le s\le2N$, with covariance $R_s=(\rho^{|i-j|})$, abbreviated $R$.
For ordered indices the source moment is
$$
\mathbb E X_{i_1}\cdots X_{i_{2a}}
=\rho^{\sum_{j=1}^a(i_{2j}-i_{2j-1})}
$$
by independent sign increments. Odd moments vanish. Two consequences
will control all Taylor errors.

**Moment bounds.** Every even source moment is nonnegative and bounded by the sum over all
pairings of products of covariances, since the consecutive pairing
already gives equality. For $S=y^\top X$ with $|y_i|\le1$,
$V=X^\top H X$ with $H$ symmetric and $|H_{ij}|\le1$, expansion
therefore gives
$\mathbb E S^{2a},\mathbb E V^a\le(2a-1)!!(\chi s)^a$.
For $V$ use even powers for absolute moments. In particular
$\mathbb E\exp(\epsilon(S^2+|V|)/s)$ is bounded uniformly for
small fixed $\epsilon>0$, by the power series, $e^{|x|}\le2\cosh x$
and Cauchy–Schwarz.

**Fourth moments.** The fourth cumulant at $i\le j\le k\le l$ is
$-2\rho^{(k-i)+(l-j)}$ after subtracting the three pairings.
Its absolute sum over all four indices is $O(s)$ by summing the
three geometric gaps. Thus every contraction below with coefficients
bounded by one has fourth-moment pairing error $O(s)$.

Write $W=V-\mathbb E V$, $a_t=t\sqrt{s}=O(t^{1/3})$. Uniformly,
$$
\log\mathbb E e^{tS-t^2 W/2}
=\frac{t^2}2 y^\top R y+
\frac{t^4}4\operatorname{tr}(HRHR)
-\frac{t^4}2 y^\top RHR y+O(t^4s+a_t^6).
\tag{3}
$$
Indeed replace $e^{tS}$ by $\cosh(tS)$ by symmetry. The degree-four
coefficient of the log is
$$
\frac{\mathbb E S^4-3(\mathbb E S^2)^2}{24}
-\frac{\mathbb E S^2 W}{4}+\frac{\mathbb E W^2}{8}.
$$
Pairing gives (3). For the remainder, the series in $a_t$ before
taking logs is absolutely bounded on a fixed small disk by the
exponential moment bound applied to $S/\sqrt s,W/s$. The constant
term is one and the series is even, so on a smaller fixed disk its log
has uniformly bounded series tail of order six.

### 2. A converse uniform over output laws

For any $n\ge N$ partition the source into consecutive blocks of
lengths in $[N,2N]$ by merging a short remainder into the last block.
Take the same lag coefficients $|h_k|\le1$ in all blocks, with
$H_{ij}=h_{|i-j|}$ for $1\le|i-j|\le 2L$ and zero otherwise.
For each full output word $y$ use the test
$$
T_y(X)=t X\cdot y-\frac{t^2}2\sum_{\rm blocks} W.
$$
The divergence inequality for each posterior $P_{X|Y=y}$ against
the source (subtract the divergence to the law tilted by $T_y$)
and $\mathbb E_X W=0$ give
$$
J=\frac{t\mathbb E X\cdot Y-I(X;Y)}n
\le \frac1n \mathbb E_Y\log\mathbb E_X e^{T_Y(X)}.
\tag{4}
$$
Here $X,Y$ denote whole words and the right side uses the original
source law inside.

**Boundary cost.** The log on the right differs from the sum of the
block logs (3) by $O(t^2)$ per cut. To see this, normalize the tilted
law separately in each block. Its two endpoint means are $O(t)$.
Indeed in the numerator for either endpoint $X_i$ only the odd
part contributes, with first term $t\mathbb E X_i S=O(t)$
and tail $O(a_t^3)=O(t)$ by the same absolute series bound.
The denominator is $1+O(a_t^2)$. The original full source density
relative to independent stationary blocks is the product of
$1+\rho X_{\rm last}X_{\rm next}$ over cuts. If $m$ is the last
mean after joining the preceding blocks and $f,g,d$ are the next
tilted block's first mean, last mean and endpoint product mean,
the new mass factor is $1+\rho mf$ and the new last mean is
$(g+\rho md)/(1+\rho mf)$. Since $|d|\le1$ and $\rho<1$, induction
keeps $|m|\le Kt$ for a sufficiently large fixed $K$ and small $t$
(take $K(1-\rho)>2\sup |g|/t$, also covering the first block).
Each log factor is therefore $O(t^2)$.

Set $C_0=1$, $C_k=0$ for $k\ge n$ and
$B=\sum_{k\ge1}\rho^k(1-C_k)\ge0$. The quadratic field term in
(3), summed, averaged and divided by $n$, is
$t^2(\chi/2-B)+O(t^2/N)$, since pairs crossing a given cut
have total positive-lag weight at most $A$. With $H=0$ we get
$$
J\le \chi t^2/2-t^2 B+O(t^{10/3}). \tag{5}
$$
Indeed $t^2/N+t^4+t^6N^2=O(t^{10/3})$. For the sharp bound
we can assume $J\ge\chi t^2/2-(\kappa+1)t^3$, so $B=O(t)$.

Now $\operatorname{tr}(HRHR)\le\chi^2\operatorname{tr}(H^2)
\le 2s\chi^2\sum_{k=1}^{2L} h_k^2$ by the row sum bound on $R$.
To estimate the last term in (3), for the restriction of $y$
to a block with $v$ internal sign changes,
$$
\|Ry-\chi y\|_1\le 2A+4Av.
$$
The missing tails cost at most $2A$ and each change spoils at
most $k$ pairs at distance $k$ in each direction. Thus replacing
$Ry$ by $\chi y$ in the quadratic form with $H$ costs $O(L(1+v))$
by its row sums and $\|Ry\|_\infty\le\chi$.
The expected total changes are at most $n(1-C_1)/2=O(nt)$.
Restoring pairs across cuts in $y^\top H y$ costs $O(L^2)$ per cut.
Since $t^4(Lt+L^2/N)=O(t^{10/3})$, (3) and (4) yield
$$
J\le\chi t^2/2-t^2 B+
\chi^2t^4\sum_{k=1}^{2L}(h_k^2/2-h_k C_k)+O(t^{10/3}).
$$
Choose $h_k=C_k$. In particular, this argument permits coefficients
depending on the entire output law, common to all conditioning words.

**Optimizing the correlations.** Zero-extend the word outside
$[1,n]$. For $0\le k\le n$,
$$
\frac1n\mathbb E\sum_{i\in\mathbb Z}|Y_i-Y_{i+k}|=1-C_k+k/n
$$
by counting mismatches and the two boundaries. The triangle
inequality therefore makes $1-C_k$ subadditive for sums of lags
at most $n$, since the linear terms cancel.
For $1\le k\le2L$ and $1\le j\le n$ division with remainder gives
$1-C_k\le(k/j)(1-C_j)+j(1-C_1)$. Multiply by $j\rho^j$
and sum, with exponentially small truncation error, to get
$$
C_k\ge 1-kB/A-O(t).
$$
Use $C_k^2=2c_k C_k-c_k^2+(C_k-c_k)^2$. The sums of $c_k$,
$kc_k$ and $c_k^2$ on positive lags are respectively
$(L-1)/2,(L^2-1)/6,L/3+O(1)$. Consequently
$$
\begin{aligned}
t^2B+\frac{\chi^2 t^4}2\sum_{k=1}^{2L}C_k^2
&\ge t^2B\left(1-\frac{\chi^2t^2 L^2}{6A}\right)
+\frac{\chi^2t^4 L}3
+\frac{\chi^2t^4}2\sum_{k=1}^{2L}(C_k-c_k)^2-O(t^4)\\
&\ge \kappa t^3+\frac{\chi^2t^4}2\sum_{k=1}^{2L}(C_k-c_k)^2-O(t^4).
\end{aligned}
\tag{6}
$$
The first coefficient is nonnegative by rounding $L$ down.
This proves the upper bound in (2), including the channels discarded
after (5) for which the upper bound already holds.

### 3. Matching trial law

Take $s=N$. Partition the integer line into cells of length $L$,
shift the grid uniformly over the $L$ offsets, color each cell
independently by a fair sign, then restrict to $s$ sites. This
trial law $Q$ has correlation matrix $C=(c_{|i-j|})$ and global
sign symmetry. Put $S=X^\top Y$, $M_j(X)=\mathbb E_Q S^j$.
Then
$$
\mathbb E_X\log\mathbb E_Q e^{tS}
=\frac{t^2}2\mathbb E M_2+
\frac{t^4}{24}\mathbb E(M_4-3M_2^2)+O(a_t^6).
$$
For justification, $z=\mathbb E_Q(\cosh(tS)-1)\ge0$ and
$|\log(1+z)-z+z^2/2|\le z^3/3$. Jensen and the source exponential
moment bound give $\|z\|_3=O(a_t^2)$,
$\|z-t^2M_2/2\|_2=O(a_t^4)$ and an $O(a_t^6)$ error in
$\mathbb E z$ after degree four (bound the cosh tails by the
first omitted power times $e^{t|S|}$).

We have $\mathbb E M_2=\operatorname{tr}(RC)=s(\chi-2A/L)+O(1)$
by the geometric sum and $s\rho^L=o(1)$. Pairing gives
$$
\mathbb E(M_4-3M_2^2)
=3\operatorname{Var}_Q(Y^\top RY)-6\operatorname{tr}(CRCR)+O(s).
$$
In fact $M_2=X^\top CX$ and $\mathbb E_X S^4=
3(Y^\top RY)^2+O(s)$ for fixed $Y$.
Every trial word has at most $s/L+1$ changes, so the variance
is $O((1+s/L)^2)$ by the row estimate in Section 2.
Also
$$
\operatorname{tr}(CRCR)=\chi^2\operatorname{tr}(C^2)+O(s)
=\chi^2(2sL/3+O(s+L^2)).
$$
For the first estimate the entrywise absolute sum of $RC-\chi C$
is $O(s)$: each column of $C$, extended by zero, has total variation
at most two, so a shift by $j$ costs at most $2|j|$ in absolute
sum. Convolve with $\rho^{|j|}$ and use the entrywise bound $\chi$
for the other factor. For the second, count pairs at each lag.

Division by $s$ now gives
$$
P(t)\ge P_s(t)\ge\chi t^2/2-At^2/L-\chi^2 t^4 L/6-O(t^{10/3}),
$$
since $t^2/s+t^4(1+L^2/s+s/L^2)+t^6s^2=O(t^{10/3})$.
The two losses sum to $\kappa t^3+O(t^4)$, proving (2).

For small $u>0$ a maximizing $t$ in the conjugate exists since
$P(t)\ge t-\ln 2$ by lossless reproduction. It is $O(u)$:
$P(t)/t$ is nondecreasing by convexity and is asymptotic to
$\chi t/2$ at zero, and a maximizer has $P(t)/t\le u$ if positive.
At $t_0=u/\chi$ the quadratic part of $tu-P(t)$ peaks. Moving
to any $t=O(u)$ loses $\chi(t-t_0)^2/2$ there and changes the cubic
by $O(u^2|t-t_0|)$, for at most $O(u^4)$ net improvement before
the remainder. This proves Claim 1.

### 4. Necessity and finite-state obstruction

Now set $t=t_0$. Under the distortion constraint,
$J\ge tu-r(u)-\Delta=\chi t^2/2-\kappa t^3-\Delta+O(t^{10/3})$.
For $\Delta\le t^3/2$ we may apply (6) and the preceding bound
on $J$, proving (1) since $L\asymp t^{-1}$. For larger excess
(1) follows by boundedness. In the small-excess case (5) gives
$1-C_1=O(t)$, hence
$|C_{k+1}-C_k|\le 1/n+2\mathbb E[\#\text{ changes}]/n=1-C_1$.
An error bounded away from zero persists over a positive fraction
of $L$ consecutive lags, contradicting (1) if $\Delta=o(u^3)$.
This proves Claim 2.

Suppose now the output has hidden transition matrix $T$, emission
mean column $e$ and hidden-state marginal rows $\pi_i$. For positive
lags the sequence
$$
d_k=\left(\frac1n\sum_{i=1}^n\pi_i\right)\operatorname{diag}(e)T^k e
$$
differs from $C_k$ by at most $k/n$, by conditional independence.
The $L$ by $L$ matrix $F_{ij}=d_{L+i-j}$, $1\le i,j\le L$,
has rank at most $m$ by splitting $T^{L+i-j}=T^i T^{L-j}$.
For $G_{ij}=c_{L+i-j}=(j-i)_+/L$, (1) therefore gives
$$
L^{-2}\|G-F\|_F^2\le
O_p(1)(\Delta/u^3+u^{1/3}+(L/n)^2).
$$
Here each lag occurs at most $L$ times, and $L/n=O(t^{1/3})$.

For $m\le L/8$ set $w=\lfloor L/(8m)\rfloor$. Apply the row
operator $D_w$ with $(D_w f)_i=f_{i-w}-2f_i+f_{i+w}$ on
$w<i\le L-w$, of norm at most four. Then
$(D_wG)_{ij}=(w-|i-j|)_+/L$. Compress rows and columns to the
same $2m$ orthonormal normalized indicators of length-$w$ intervals
starting at $w+1+2aw$, $0\le a<2m$. They fit because
$(4m+1)w\le L$. The compressed matrix is diagonal with entries
$(2w^2+1)/(3L)$ by summing the triangle within each interval.
The compressed $D_w F$ has a kernel of dimension at least $m$.
Testing on an orthonormal basis of that kernel gives
$$
16\|G-F\|_F^2\ge m((2w^2+1)/(3L))^2\gtrsim L^2/m^3.
$$
For $m>L/8$, $m^{-3}=O(t^3)$ already. This proves Claim 3.

## Verification

The [exact checker](code/low_rate.py) uses rational arithmetic at
$p=1/4$. It compares the coefficients through degree four in (3)
with direct enumeration including the fourth cumulant, checks the
endpoint joining recursion against a full path sum, and checks the
random-grid fourth-order identity and the rank argument's compressed
matrix. Run from the repository root with

```sh
python3 -B attempts/binary-markov-rate-distortion/code/low_rate.py
```

The checks are finite consistency tests. The uniform remainders and
asymptotic conclusions rest on the arguments above and await review.
The catalog has `lean_status: pending` and no paired frozen statement.
`lean/InfoTheory/Known/MarkovSource.lean` defines the same source,
average Hamming distortion and infimum of normalized block rates.
No Lean verification is claimed.

## Dead ends

A fixed number of reproduction states fails at cubic order by Claim 3,
including any fixed-order homogeneous binary Markov output. This
does not bound the number of parameters needed to describe a process
with unbounded memory. The full interval remains open.

A fixed grid with independent signs also loses at cubic order.
For full cells its correlation matrix has $\operatorname{tr}(C^2)=sL$
instead of $2sL/3+O(s+L^2)$. The change-count and column-variation
bounds still apply, and counting pairs gives the same $A/L$ loss
up to boundary errors. Its optimized loss coefficient on the scale
$L\asymp1/t$ is $\min_{x>0}(A/x+\chi^2 x/4)=\chi\sqrt A>\kappa$.
Mixing the grid offset inside the trial law before taking the
logarithm is essential to this construction.

## References and novelty check

I read the problem and [the sole previous attempt](2026-12-12-codex-scheduled.md).
I searched for binary symmetric Markov source rate–distortion with
“low rate”, “high distortion”, “zero rate”, “Taylor expansion”,
“Berger bounds” and “asymptotics”. I checked the following primary
comparisons.

- S. Jalali and T. Weissman, [New Bounds on the Rate-Distortion Function of a Binary Markov Source](https://web.stanford.edu/~tsachy/pdf_files/New%20Bounds%20on%20the%20Rate-Distortion%20Function%20of%20a%20Binary%20Markov%20Source.pdf), ISIT 2007, (12)–(13). The width guarantee $1/(k+1)$ bits in (12) alone needs $k\gg u^{-3}$ for cubic resolution. Here a trial block of order $u^{-4/3}$ and a separate converse give $O(u^{10/3})$ error.
- B. Krishnamachari, [A Block Hierarchy for Rate-Distortion and Dispersion of Binary Markov Sources](https://arxiv.org/html/2603.07435v4), v4, Nov. 19, 2026, ``1–3, especially Theorem 2. Exact small-block branches and interior dispersion results leave the joint large-block, vanishing-rate limit studied here.

I did not find the cubic coefficient, the correlation stability
estimate or the state lower bound in the sources checked. I did not
verify Berger's 1977 original in full and make no priority claim for
the quadratic term. Broader priority remains uncertain.
