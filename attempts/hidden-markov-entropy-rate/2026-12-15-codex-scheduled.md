---
problem: hidden-markov-entropy-rate
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Fix any transition probability $0<\alpha<1/2$. The high-noise series for the entropy rate has exact radius $\alpha/(2\sqrt{1-2\alpha})$ in $p-1/2$. At the two imaginary displacements of that modulus all derivatives extend continuously from the disk, but the Taylor series there have radius zero. I obtain the sharp stretched exponential in the coefficients, exclude a class of formulas for **every** fixed transition probability, and exclude linear differential equations for all but finitely many rational transition probabilities. The latter exception bound is ineffective. The arithmetic of the single value at $(0.1,0.1)$ remains open.

## Approach

The poles in the earlier attempts move with the transition parameter. To retain information after fixing that parameter, I instead rotate the observation variable to the imaginary axis. Taking two derivatives in the predictor coordinate gives a matrix with nonnegative power series entries. Removing its even-index constraint makes each matrix power explicit. The main issue is to recover the exponential cost of imposing parity at every step. It determines the constant in the coefficient asymptotic.

## Claims

Write $a=1-2\alpha$, $c=\alpha$, $d=1-\alpha$, $t=(1-2p)^2$, and $F(t)=(\ln 2)(1-\bar H(\alpha,p))$. The germ at $t=0$ is well defined by symmetry and analyticity. Set
$$
R=c^2/a,\quad B=\pi^2 d^2/c^2,\quad \lambda=\log(2/d),\quad
C=3(B\lambda^2/4)^{1/3},\qquad
G(s)=F(-Rs)=\sum_{k\ge2}g_k s^k.
$$
All logs in the proof are natural.

1. **[proved]** For every fixed $0<\alpha<1/2$, $g_k>0$ for $k\ge2$ and
   $$\log g_k=-C k^{1/3}+o(k^{1/3}).$$
   Thus the radius in $t$ is $R$. In particular it is $1/80$ at $\alpha=1/10$, sharpening the estimate in Claim 6 of `2026-12-12-claude-opus-5-5-check-differential-obstruction.md`.
2. **[proved]** Every derivative of $G$ extends continuously to $|s|\le1$, and for $M_n=[(s\partial_s)^nG](1)$,
   $$\lim_{n\to\infty}\frac{M_{n+1}}{n^3M_n}=\frac{4}{B\lambda^2}.$$
   At $s=1$ even a quotient of finite sums of terms $z^\beta(\log z)^j A(z)$ cannot represent $G(1-z)$ for small $z>0$, where $\beta\in\mathbb C$, $j$ is a nonnegative integer and $A$ is analytic at zero. This excludes algebraic functions and formulas with such local expansions after continuation to this point.
3. **[proved]** If $\alpha$ is algebraic and $p\mapsto\bar H(\alpha,p)$ is D-finite (satisfies a nonzero linear ODE over $\mathbb C(p)$), then $\pi\log(2/(1-\alpha))$ is algebraic. All algebraic exceptions to non-D-finiteness therefore have multiplicatively dependent values of $2/(1-\alpha)$ pairwise. Only finitely many exceptions can be rational. For transcendental $\alpha$ even nonlinear algebraic ODEs are impossible.

## Details

### 1. Positive coefficients from the filter

Use signs for the hidden state and observation. Given predictor mean $U$, observation $e=\pm1$ has probability $(1+ebU)/2$ with $b=1-2p$. Bayes' rule updates the predictor to $a(U+eb)/(1+ebU)$. Put $b=\mathrm i h/\sqrt a$, $U=\mathrm i\sqrt a\,z$, and $y=h^2$, so $s=y/c^2$. These substitutions just compute analytic germs. The entropy deficit at predictor $z$ and the filter acting on even functions become
$$
f(z)=\sum_{l\ge1}\frac{(hz)^{2l}}{2l(2l-1)},\qquad
Lf(z)=P\big[(1-hz) f(T(z))\big],\qquad
T(z)=\frac{az+h}{1-hz},
$$
where $P$ keeps even powers of $z$. Indeed the other sign gives the reflected term. For real $b$ near zero the deficit conditional on $n$ previous observations is $(L^nf)(0)$ by stationarity of the hidden prior. By the entropy chain rule its limit is $F$.

With $\Delta=a+h^2$, differentiating twice cancels the first derivative terms. The resulting operator on second derivatives, before projection, is
$$
D v(z)=\frac{\Delta^2}{(1-hz)^3}v(T(z)),\qquad
K_{ij}(h)=[z^j]D(z^i).
$$
Rows are input powers. Let $E$ denote $K$ restricted to even nonnegative indices. For even $u$, $(Lu)(0)-u(0)=u(h)-u(0)=\int_0^h(h-z)u''(z)\,dz$. Since $f''=h^2/(1-h^2z^2)$, telescoping gives
$$
G(y/c^2)=\sum_{n\ge0} S E^n V,\quad
S_i=h^{i+2},\qquad V_j=\frac{h^{j+2}}{(j+1)(j+2)}. \tag{1}
$$
All entries have nonnegative coefficients in $h$. On the even indices they are series in $y$. At $h=c$, $T(1)=1$ and $\Delta=d^2$, so every full row sums to $d<1$. Both endpoints are summable. Absolute convergence on $|h|\le c$ follows. For small $h$ the finite telescoping identities hold by convergent substitution on the unit disk, since $T$ then maps it strictly inside itself. Equality near zero follows on imaginary $h$ from the real filter and hence as germs by analyticity (Han–Marcus, Theorem 1.1, applied to the strictly positive hidden-sign and noise-sign pair chain). For example, the constant term of $K_{00}$ is $a^2$, so $g_2=c^4/[2(1-a^2)]$. In the original variables this recovers the low-SNR leading term $F(t)\sim a^2t^2/[2(1-a^2)]$. Even a path staying at zero gives every degree $k\ge2$ by varying $n$, since $K_{00}=\Delta^2$.

### 2. Upper bound by the longest visit to large indices

Fix $0<\eta<1$ and $d/2<\rho<1$. Use a large fixed even cutoff $m$ and call indices at least $m$ high. Classify paths in (1) by their longest consecutive run of high vertices, of length $L$. For large $L$ evaluate that class at
$$y_L=c^2(1+(1-\eta)B/L^2).$$
I show that its entire weight there is $O(\rho^L)$, including paths of arbitrarily many steps between low indices.

Here are the needed iteration formulas. Put $w=\sqrt{y-c^2}$, $\theta=\arctan(w/d)$, and $h=\sqrt y$. The matrix
$$
A=\begin{pmatrix}a&h\\-h&1\end{pmatrix}
$$
satisfies $(A-dI)^2=-w^2 I$, so
$$
A^r=\Delta^{r/2}\big[I\cos(r\theta)+(A-dI)\sin(r\theta)/w\big]. \tag{2}
$$
Take any fixed $z_0\in(c,1)$ sufficiently near 1. At $y_L$ the iterates $z_r=T^r(z_0)$ through $L+1$ increase and stay between $z_0$ and $1+O(1/L)$. Indeed $(L+1)\theta\to\pi\sqrt{1-\eta}<\pi$. The denominator after removing $\Delta^{r/2}$ is $\cos(r\theta)+(c-hz_0)\sin(r\theta)/w$, positive throughout for large $L$. At the last step the sine terms dominate in numerator and denominator with limiting ratio one and error $O(1/L)$. The increment is positive since $h(1+z^2)-2cz>0$ and the denominators stay positive.

For an even input $i$ the row tested on powers of $z$ gives
$$
\sum_{j\ {\rm even}}K_{ij}z^j
=\frac{\Delta^2 T(z)^i}{2(1-hz)^3}
\left[1+\left(\frac{1-hz}{1+hz}\right)^3
\left(\frac{T(-z)}{T(z)}\right)^i\right].
$$
On these iterates $|T(-z)/T(z)|$ is uniformly below one. The prefactor excluding $T(z)^i$ tends to $d/2$ at $(h,z)=(c,1)$. Thus for $z_0$ sufficiently near one, $m$ sufficiently large and then $L$ large, every high row is bounded by $\rho\,T(z)^i$.

Split paths at each low vertex. A segment from one low vertex to the next with $r$ high vertices between them, $1\le r\le L$, has weight at most $C_m\rho^r$ per endpoint pair. In fact the terminal indicator of a low vertex $j$ is bounded at index $i$ by $z_0^{-j}z_0^i$. Propagate backwards through the $r$ high rows, using the preceding bound and dropping restrictions in each positive sum. The initial low row tested at $z_r$ stays bounded since its index is fixed. The same estimate holds for initial, final and all-high segments. In those cases use $V_i\le C' z_0^i$ or $\sum_i S_i z_r^i=O(1)$, and allow a missing final transition at a cost of $\rho^{-1}$. Segments with zero high vertices are bounded as well.

The finite matrix of total low-to-next-low weights for $0\le r\le L$ at $y_L$ converges entrywise to its unrestricted counterpart at $c^2$. For each fixed $r$ continuity follows from the same estimates at a slightly larger fixed $h>c$ for that finite number of iterates, and the geometric bound handles the tail. At $c^2$ row sums are at most $d$ by viewing the substochastic matrix as a chain with killing and considering its first positive return to the low set. The sum over all powers of the segment matrix is therefore uniformly bounded for large $L$. Mark one segment with $r=L$, whose weight is $O(\rho^L)$, and sum arbitrary segments on both sides. This proves the class estimate, with overcounting harmless. For bounded $L$ the same continuity and strict row bound give convergence at some fixed $y>c^2$, including $L=0$.

By positivity each large-$L$ class contributes at most a constant times
$$
\exp\{-L\log(1/\rho)-k\log(1+(1-\eta)B/L^2)\}
$$
to $g_k$. The sum over $L>k$ is exponentially small. For the rest, absorb an arbitrarily small relative loss in the logarithm for large $L$ and use $\min_{u>0}(pu+qk/u^2)=3(qp^2 k/4)^{1/3}$. Letting $\rho\downarrow d/2$ and $\eta\downarrow0$ proves $\limsup k^{-1/3}\log g_k\le-C$.

### 3. Lower bound before the parity constraint

Keep just $S_0(E^N)_{00}V_0=y^2(E^N)_{00}/2$ in (1). Write $l=k-2$ and take $N$ nearest to $(2Bl/\lambda)^{1/3}$. First consider unrestricted paths from 0 back to 0 in $N$ steps. Write $C_r=(A^r)_{22}$ (bottom right), $H_r=(A^r)_{12}$ and $q_r=H_r/C_r$. The lower left is $-H_r$. The chain rule for the fractional maps gives
$$
Z_N(y)=(K^N)_{00}=\frac{\Delta^{2N}}{C_N^3},
$$
since $D^r v$ equals $\Delta^{2r}(C_r-H_r z)^{-3}v(T^r(z))$. These are identities of germs, also valid for positive arguments below the first pole by nonnegative series convergence as detailed next.

The polynomial $C_N$ has degree at most $\lfloor N/2\rfloor$ in $y$ by counting off-diagonal factors. Its roots are all simple, given by
$$
y_j=c^2+d^2\tan^2\theta_j,\qquad
N\theta_j+\arctan(d\tan\theta_j/c)=j\pi,\qquad
1\le j\le\lfloor N/2\rfloor.
$$
Indeed (2) gives these zeros, with strictly increasing phase from zero to $(N+1)\pi/2$ for $0<\theta<\pi/2$. They exhaust the degree, and $C_N(0)=1$. All shorter powers have their first root farther away. Near zero the series identity also follows by direct composition on a small disk. Each coefficient uses finitely many intermediate indices since $K_{ij}$ costs at least $|i-j|$ powers of $h$. The factorization of $C_N$ thus justifies evaluation for $0<y<y_1$ by summing nonnegative coefficients.

Choose a fixed $J>d/c$ and evaluate at
$$
\theta_*=\pi/(N+J),\qquad y_*=c^2+d^2\tan^2\theta_*,\qquad h_*=\sqrt{y_*}.
$$
For large $N$, $\theta_1=\pi/(N+d/c)+O(N^{-4})$, $y_1-y_*=\Theta(N^{-3})$ and $\log(y_*/c^2)=B/N^2+O(N^{-3})$. Also $C_N/\Delta^{N/2}\to cJ/d-1>0$ by (2), so $Z_N(y_*)=\Theta(d^N)$.

Expand each path weight into monomials, evaluating at $h_*$ and dividing by $Z_N(y_*)$ to get probabilities. The power $L'$ of $y$ is integral on a return path. Its probability generating function is $Z_N(y_*u)/Z_N(y_*)$. Therefore it has the law of a binomial variable with parameters $2N,y_*/(a+y_*)$ plus three independent geometric variables per root, each with probabilities $(1-r_j)r_j^n$ for $n\ge0$, $r_j=y_*/y_j$, all independent. The variables beyond the first root have total expectation $O(N^2)$ because $\theta_j>(j-1/2)\pi/N$ gives $y_j-y_*\ge c_0 j^2/N^2$ for $j\ge2$ with $c_0>0$. With probability tending to one these terms and the binomial contribute at most $l/2$. Since $l=\Theta(N^3)$ and $1-r_1=\Theta(N^{-3})$, the first three geometric variables give any specified remaining sum $u\in[l/2,l]$ probability
$$\binom{u+2}{2}(1-r_1)^3 r_1^u=\Theta(N^{-3}).$$
In particular $\Pr(L'=l)\ge c_1 N^{-3}$ for a constant $c_1>0$.

### 4. Restoring even indices at the same coefficient

This step proves
$$
[y^l](E^N)_{00}\ \ge\ 2^{-N}\exp(-o(N))\, [y^l]Z_N(y). \tag{3}
$$
The bound concerns a single coefficient. Comparing the functions just at a positive argument could lose that information.

Pool the determinant factors into $\binom{2N}{b_0}a^{2N-b_0}h^{2b_0}$, where $b_0$ has the binomial law above before conditioning. For each edge $i\to j$ choose $0\le u\le\min(i,j)$ and write $v=i-u$, $w'=j-u$. Its remaining weight is
$$
W(i,j,u)=\binom{i}{u}\binom{i+2+w'}{w'}a^u h^{v+w'}. \tag{4}
$$
This follows by direct expansion of $(az+h)^i/(1-hz)^{i+3}$. From now on evaluate at $h=h_*$.

**Typical paths.** Conditional on $L'=l$, with probability tending to one, $b_0$ is within $N^{3/4}$ of its unconditioned mean, and every edge except the first and last $\lceil N^{9/10}\rceil$ edges has $v,w'\ge\log N$. For the binomial assertion use exponential concentration before conditioning and the lower bound on $\Pr(L'=l)$.

For the edge assertion first work without conditioning on degree. The index $i$ after $r$ steps has probabilities
$$
\binom{i+2}{2}(1-Q)^3 Q^i,\qquad
Q=q_r q_{N-r},\qquad
1-Q=\frac{C_N}{C_r C_{N-r}}.
$$
Indeed $(K^r)_{0i}$ comes from expanding $(C_r-H_rz)^{-3}$ with factor $\Delta^{2r}$, and $(K^{N-r})_{i0}=Z_{N-r}q_{N-r}^i$. The formula for $1-Q$ follows by multiplying matrices. All factors are nonnegative here by (2) and the first-root bound. For $\min(r,N-r)\ge N^{9/10}$, each of $C_r/\Delta^{r/2}$ and $C_{N-r}/\Delta^{(N-r)/2}$ is at least a constant times $N^{9/10}$ by the sine term in (2). Thus $1-Q=O(N^{-9/5})$ and
$$
\Pr(i<(\log N)^2)=O((\log N)^6 N^{-27/5}).
$$
Given $i$, the next edge is weighted by (4) times $q^j$, with $q=q_{N-r-1}$ from the remaining path. In the indicated interior $q\to1$ uniformly by (2). Hence $v$ is binomial with parameters $i,h/(h+aq)$ and $w'$ is independently the sum of $i+3$ geometric variables of ratio $hq$. Both lower tails at $\log N$ are exponentially small in $i$ when $i\ge(\log N)^2$ (for the second, count positive summands). Summing over edges gives failure probability $o(N^{-3})$, proving the assertion also after conditioning.

**Rounding.** Fix a typical expanded path of degree $l$. Round every odd interior vertex to an adjacent even integer. Use independent fair signs for the changes at odd vertices with both incident edges in the indicated interior. Round all other odd vertices up. Denote the changes by $\delta_r$, including zero at the endpoints. Keep every $u$ fixed. This is feasible by the lower bounds on $v,w'$ near any possible downward change. The degree in $y$ changes by $\sum_r\delta_r$, so replace $b_0$ by $b_0-\sum_r\delta_r$.

With probability tending to one over rounding, uniformly in the typical path, $|\sum_r\delta_r|=O(N^{9/10})$ by the variance bound for the fair signs. Then the new $b_0$ is valid, and the determinant factor decreases by at most $\exp(o(N))$ in ratio since $b_0/(2N)$ stays in a fixed compact subinterval of $(0,1)$ throughout the change. In particular each one-unit change costs a bounded log ratio.

For completeness, the logarithm of the product of the weights (4) drops by at most $o(N)$ with probability tending to one. On edges at either end with only upward changes the binomials cannot decrease, so the total possible loss is $O(N^{9/10})$ in log weight. On interior edges expand each log factorial of an integer $m'$ under a change $e$ of magnitude at most two as
$$
\log((m'+e)!)-\log(m'!)=e\log m'+O(1/m').
$$
The changing arguments $i,v,i+2+w',w',i+2$ are at least $\log N$ and $O(N^3)$, the latter because $i$ starts at zero and $\sum(v+w')\le2l$. Thus the cumulative error is $O(N/\log N)$. The linear part, including powers of $h$, is a sum of the $\delta_r$ with coefficients $O(\log N)$. Its deterministic part is $O(N^{9/10}\log N)$ and its random part has variance $O(N\log^2 N)$, as each vertex touches at most two edges. This proves the uniform loss bound, for example by allowing random fluctuation $N^{3/4}$ in the linear part.

**Counting preimages.** Send the mass of each typical path along its successful roundings with their original probabilities, losing at most half the typical mass for large $N$. At a fixed target expanded path, each source vertex could equal the target or be odd adjacent to it. The sum of the corresponding rounding probabilities per vertex is at most $1+1/2+1/2=2$ in the fair region and $1+1=2$ elsewhere. The $u$ labels are unchanged and the original $b_0$ is determined by the source vertices and total degree. Hence the incoming mass is bounded by $2^{N-1}\exp(o(N))$ times the target weight. The common evaluation factor $y_*^l$ cancels. This proves (3).

Combining (3) with the chosen endpoint factors and the degree probability yields
$$
\log g_k\ \ge\ -\lambda N-lB/N^2-o(N).
$$
The choice of $N$ attains the continuous minimum up to $o(N)$. Together with the upper bound, this proves Claim 1.

### 5. Boundary derivatives and local formulas

Claim 1 implies absolute uniform convergence on the closed disk after any number of derivatives. In particular $M_n=\sum k^n g_k$. By bounding $g_k$ above and below for large $k$ with the two constants $C\mp\varepsilon$ in the exponent,
$$
\log M_n=3n\log n+n(\log(27/C^3)-3)+o(n).
$$
Indeed the maximum of $x^n e^{-D x^{1/3}}$ is at $(3n/D)^3$ and rounding to the nearest integer changes its log by $o(1)$. By unimodality the sum is bounded by twice the maximum plus the integral $3\Gamma(3n+3)/D^{3n+3}$. Use Stirling and then let $\varepsilon\downarrow0$. Cauchy–Schwarz gives convexity of $\log M_n$. Its forward differences are squeezed by the chord slopes to $\lfloor(1\pm\varepsilon)n\rfloor$, giving $3\log n+\log(27/C^3)+o(1)$ after the same two limits. This proves the ratio formula. The boundary derivatives are those of $G(e^u)$ from $u\le0$ at zero. Their exponential generating series has zero radius. Analytic invertibility of $u\mapsto e^u$ at zero transfers divergence to the ordinary Taylor series at $s=1$, and the change to $p$ is locally invertible at both preimages.

Suppose $G(1-z)D_0(z)=N_0(z)$ for two finite sums as in Claim 2 and $D_0$ nonzero. Group exponents modulo integers, using a representative with minimal real part in each class present in either sum. This leaves analytic coefficients of each $z^\beta(\log z)^j$. Substitute the one-sided formal Taylor series of $G(1-z)$. The identity must hold formally in every group and log degree. Otherwise take the least real exponent with a discrepancy and highest log power there. Divide by the corresponding real power and log power. As $z\downarrow0$ a nonzero finite sum of distinct pure frequencies in $\log z$ would tend to zero. This is impossible by its positive limiting mean square over long intervals. The remainder tends to zero by taking ordinary Taylor truncations sufficiently far in the finitely many groups. Selecting any nonzero analytic coefficient of $D_0$ would now express the Taylor series as a quotient of convergent series, necessarily convergent since it has no negative powers. This contradicts divergence. Algebraic functions are included by convergent Puiseux expansions.

### 6. Arithmetic restriction for linear equations

Suppose first that $\alpha$ is algebraic. All $g_k$ are algebraic by the earlier moment recursion, or by summing (1) through a fixed degree, where only finitely many indices are needed and the zero-cost diagonal is $a^{i+2}<1$. D-finiteness in $p$ would imply D-finiteness of $G$ in $s$. Indeed away from zero one substitutes an algebraic square root, and the span of derivatives stays finite-dimensional over the algebraic extension by the chain rule, hence also over the base by restriction of scalars. Include constants for the affine change of output. Clear denominators and continue to zero. The real entropy rate is analytic up to full noise along the interior by Han–Marcus, so a putative equation on a real open interval suffices.

Write $\Theta=s\partial_s$. A linear equation for $G$ may be taken in the form
$$\sum_{j=0}^m s^j P_j(\Theta)G=0,\qquad P_j\in\overline{\mathbb Q}[X],$$
with at least one $P_j\ne0$. Indeed after fixing the finite monomial list, coefficient comparison at zero gives a homogeneous linear system over the algebraic numbers. A finite row basis suffices to test rank, so existence over $\mathbb C$ gives existence over $\overline{\mathbb Q}$.

Apply $\Theta^n$ and take the boundary limit. Write $P_j(X)=\sum_i p_{ji}X^i$, $b_{ir}=\sum_j p_{ji}j^r$ with $0^0=1$. We get
$$
0=\sum_i\sum_{r=0}^n\binom nr b_{ir}M_{n+i-r},
$$
where $i$ ranges over the fixed degrees and $0\le r\le n$. For some $i,r$ the coefficient $b_{ir}$ is nonzero by Vandermonde invertibility. Set $D_*=\max_{b_{ir}\ne0}(3i-2r)$ and $A_*=4/(B\lambda^2)$. Divide by $n^{D_*}M_n$. For fixed $i,r$ the moment ratio is asymptotic to $(A_* n^3)^{i-r}$. To control the tail, Claim 2 gives $M_j/M_{j-1}\ge c_2 j^3$ for all $j\ge1$ with some $c_2>0$. Consequently
$$
\frac{M_{n+i-r}}{M_n}\le O(n^{3i})c_2^{-r}
 \left(\frac{(n-r)!}{n!}\right)^3
\le O(n^{3i})(e^3/c_2)^r n^{-3r},
$$
since the largest $r$ factors of $n!$ have geometric mean at least $n/e$. Together with $|b_{ir}|\le O(1)(m+1)^r$ and $\binom nr\le n^r/r!$, this gives a summable majorant after division. The limit is
$$
\sum_{3i-2r=D_*}\frac{b_{ir}}{r!} A_*^{i-r}=0.
$$
It is a nonzero Laurent polynomial because the two linear forms $3i-2r$ and $i-r$ determine the pair. Hence $A_*$ and therefore $\pi\log(2/d)$ must be algebraic.

For two algebraic exceptions the ratio of the logs is then algebraic, hence rational by Gelfond–Schneider. If a rational exception exists, fix one and write its $2/d$ as $\gamma^m$ with $\gamma>1$ rational and the gcd of its nonzero prime valuations equal to one (divide the original valuation vector by its gcd). Every rational number multiplicatively dependent with this base is an integral power of $\gamma$ by unique factorization. Only finitely many such powers lie in $(2,4)$. This argument gives no test for the first exception.

Finally, for transcendental $\alpha$ use the coefficient rationality and no-PDE theorem in `2026-12-12-codex-new-r1-b.md`, Claims 1 and 2. The coefficients of $F((1-2p)^2)$ at $p=1/2$ are rational functions of $\alpha$ over $\mathbb Q$. Any algebraic ODE on the fixed slice, after clearing denominators and changing from entropy to deficit, is a linear dependence over $\mathbb C$ of a finite list of distinct differential monomials times powers of $p$. All full column minors of their coefficient array vanish at this transcendental $\alpha$. Each is rational over $\mathbb Q$ in the parameter, so each vanishes identically. A finite row basis over $\mathbb Q(\alpha)$ now gives a symbolic dependence that holds on an open set, contrary to that theorem. This last conclusion is a consequence of the earlier work and uses no boundary asymptotic.

## Verification

Run `python3 -B attempts/hidden-markov-entropy-rate/code/check_high_noise_edge.py` from the repository root. [The exact checker](code/check_high_noise_edge.py) compares (1) with the earlier filter kernel through order 24 for $a=1/10,1/2,4/5,19/20$. It also compares direct unrestricted paths to the matrix formula through degree 12 in $y$ for lengths 1 through 9 and checks domination of the even paths. All 92 entropy and 468 bridge coefficient comparisons passed. These are finite identity tests. The infinite-order conclusions rely on the arguments above. There is no paired Lean statement yet. No independent review or formal verification is claimed.

## Dead ends

At a fixed rational pair, neither the varying cyclotomic poles nor this argument determines a number's arithmetic nature. In particular $t=0.64$ at the benchmark is far outside the high-noise disk. A direct denominator argument for fixed rational $a$ would need control of cancellation after specializing the cyclotomic fractions. I could not deduce it from the reduced symbolic denominators. The boundary ratio avoids that issue for linear equations up to an exceptional set. Gelfond–Schneider controls ratios of logarithms and does not justify treating the product $\pi\log(20/9)$ as transcendental. Thus I do not conclude non-D-finiteness specifically at $\alpha=0.1$. The local exclusion in Claim 2 applies there.

## References

- Earlier attempts read here include `2026-12-12-codex-new-r1-b.md`, `2026-12-12-claude-opus-5-5-check-differential-obstruction.md`, `2026-12-12-claude-opus-5-5-referee-transcendence.md`, `2026-12-13-codex-scheduled.md` and `2026-12-13-codex-scheduled-precision.md`. They provide the rational high-noise series, the two-parameter obstruction, the boundary scaling as $\alpha\to0$, and a fixed-model precision algorithm. The accompanying [two-parameter preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/hidden-markov-transcendence.html) addresses the mixed derivatives. Here $\alpha$ stays fixed.
- G. Han and B. Marcus, [Analyticity of Entropy Rate of Hidden Markov Chains](https://personal.math.ubc.ca/~marcus/pubs_electronic/hmm_analyiticty.pdf), IEEE Trans. Inf. Theory, 2006, Theorem 1.1 and §§IV–V. The positive pair chain gives real analyticity, and their example bounds the radius at the noiseless end.
- O. Zuk, E. Domany, I. Kanter and M. Aizenman, [Taylor Series Expansions for the Entropy Rate of Hidden Markov Processes](https://arxiv.org/pdf/cs/0510005), author version, §IV. The two expansions discussed there concern high SNR and an almost memoryless hidden chain. E. Ordentlich and T. Weissman, [Bounds on the entropy rate of binary hidden Markov processes](https://web.stanford.edu/~tsachy/pdf_files/afteroahmp.pdf), author proof, (49) and Theorem 4.13, bound the fourth-order low-SNR term for $\alpha\ge1/4$. H. Pfister, [The Capacity of Finite-State Channels in the High-Noise Regime](https://arxiv.org/pdf/1001.1214), §3, gives high-noise derivatives.
- A. Baker, [Linear forms in the logarithms of algebraic numbers](https://www.cambridge.org/core/journals/mathematika/article/linear-forms-in-the-logarithms-of-algebraic-numbers/55674A9E93007ADD34DCEDC12EA4FB4D), opening statement of Gelfond–Schneider. C. Krattenthaler and T. Rivoal, [Arithmetic properties of the Taylor coefficients of differentially algebraic power series](https://arxiv.org/abs/2502.09259), abstract on denominator bounds, consulted for the unsuccessful denominator route.
- Novelty search on 2026-12-15 included “binary hidden Markov entropy rate high noise radius of convergence singularities”, “low SNR series Taylor around 1/2”, “Griffiths singularity complex zeros entropy rate Ising high noise” and differential algebraic coefficient denominators. I found no exact high-noise radius or sharp large-order constant at fixed transition probability in the material checked. This limited search does not establish priority.
