---
problem: lempel-ziv-redundancy-markov
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For positive first-order Markov sources with **at most five states**, the factorial LZ78 redundancy times $\log_2 n$ converges exactly in the nonlattice case. The earlier classification stopped at three states. For larger alphabets a counterexample to the balance-fiber criterion would require **two disjoint classes of coordinates related by positive affine maps with nonzero imaginary shifts**, in a minimal projected system specified below.

## Approach

I audited [December 12](2026-12-12-codex-new-r1-e.md), [December 13](2026-12-13-codex-scheduled.md), and [December 14](2026-12-14-codex-scheduled.md), abbreviated D12, D13, D14. The general oscillation question remains the hard step. A proper balance fiber may lack a positive point, so the equal-rate factors in D14 (4) need not agree. I allow linear quotients of the balance equations, eliminate all contacts where shifts are absent, then use harmonic functions to rescale any curve with only one shifted class. The rescaling removes its shifts. For two pairs I use higher derivatives to force eventual exact cancellation, then compare entire functions on expanding circles. This avoids assuming that the remaining stack sizes stay bounded under projection or continue analytically at a boundary.

## Claims

1. **[proved]** D12 (Claim 1), D13 (Claim 1), and the sufficient condition and compact-set conclusion of D14 (Claims 1–2) hold with the exact factorial convention in the problem. In particular, the cluster interval for each positive matrix is the range of the explicitly specified profile below, and possible lattice exceptions are locally finite for fixed alphabet size.
2. **[proved]** All proper balance fibers on at most **three coordinates** are discrete, for every alphabet size. More generally, any failure of discreteness implies the two-class obstruction of the Summary, even allowing the linear projections described below. Hence every lattice matrix on at most **four states** has a nonconstant redundancy profile.
3. **[proved]** The four-state matrix in Verification has full rank, four distinct phases, nonconstant phrase-start proportions and oscillating scaled redundancy.
4. **[proved]** For five states every proper unprojected balance fiber is discrete. Hence all five-state lattice profiles are nonconstant, including those with repeated phases.

## Details

### Claim 1. Audit of the full chain of inputs

Use D12's $a_{ij}=-\ln p_{ij}$, stationary row $\pi$, entropy in nats $h=\sum_{ij}\pi_i p_{ij}a_{ij}$, and the maximal span $d$ of the directed cycle costs when they generate $d\mathbb Z$. Otherwise they generate a dense subgroup. With the explicit integral or sum defining $(A_i,T_i)$ in D12 and the equivalent Fourier data in D13 (2)–(3), the answer up to $o(1)$ is
$$
\begin{aligned}
q(x)&=\sum_i q_i(x)T_i(x+\ln q_i(x)),\\
B(x)&=\sum_i q_i(x)\{\ln q_i(x)+hA_i(x+\ln q_i(x))\},\\
\rho_n\log_2 n&=\frac h{(\ln 2)^2}\left(\ln s-1-B\left(\ln\frac{nh}{\ln n}\right)\right)+o(1).
\end{aligned}                                                     \tag{1}
$$
All profiles are constant in the dense case and continuous $d$-periodic otherwise. The phase tends to infinity with increments tending to zero. The problem has `lean_status: pending`; there is no paired frozen statement in the Problems directory. The scope here is precisely the displayed problem, excluding LZ77 and higher-order sources.

I use the proofs in the cited files, with the following checks and details of potentially sensitive steps.

* **D12.** The mark is one letter after the new node, so conditioning on the stored prefix gives the row of its final letter. Previously revealed marks select the next stack but reveal nothing about the next unused key there. Removing a key preserves tree inclusion through subsequent insertions and leaves a one-node size difference. Replacement via deletion thus bounds the changes of the capped depth total by $2R$ and of the row total per coordinate by two. The union over all $k\le m$ costs only a polynomial factor against $\exp(-c m^{1/3}/\ln^2 m)$ at threshold $m^{2/3}$. Truncation contributes at most $O(m^2)m^{-8}$ to the mean. The expected fixed-count error after Poisson coupling is $O(\sqrt m\ln(m+2))$ by the match bound and the Poisson tail. All of these controls apply before substituting the adaptive stack counts.
* In the renewal step the return group is the cycle group by insertion and subtraction of closed walks. Occupation before a first return to $j$ has mean row $\pi/\pi_j$, giving mean cost $h/\pi_j$. The exponentially bounded continuous rewards are directly Riemann integrable. Janson [2, A.7] applies to their signed parts separately, and the positive minimum step bounds absolute reward sums uniformly under the first-hit shift. Since $a_{ij}\equiv c_j-c_i\pmod d$, the shift in the renewal sum is $+c_i-c_j$. The fixed-point comparison subtracts the same row of mass $s\min p_{ij}$ from the unit expected increments. It gives strict contraction even in the uniform case, where the factor is zero. The inversion at counts near $nh/(y+B(y)\pm\delta)$, $y=\ln(nh/\ln n)$, brackets the completed count including equality. Its failure probability times $O((\ln n)^2)$ tends to zero. Stirling gives the $-1$ in (1), and the two bit conversions give $(\ln 2)^{-2}$.
* **D13.** For the finite Poisson second derivatives $C$ the initial data are $(\mathbf 1,(P-I)P)$ and $v_{k+1}=(I-M_{k+2})v_k$ for $v_k=(-1)^k C^{(k)}(0)$, $M_u=(p_{ij}^u)$. Thus inverse factors in $U$ act in increasing order left to right. The weighted path bound $\prod_{\ell\ge2}(1-p_*^{\ell-3/2})^{-1}$ is finite and controls the logarithmic moment as well. In the mean calculation the lower-end contribution from $(1-\pi F')/z$ is $-1$ after integration by parts, the mark counterpart vanishes by stationarity, and integrating the exponential terms gives the **positive** $\pi U'(0)V$ terms. At nonzero harmonics the terminal-state phase follows by telescoping. Local analyticity in $P$ here needs only bounded complex exponent neighborhoods of zero for the means. At imaginary harmonics one uses real probabilities, without a uniform complex neighborhood in $P$ over unbounded imaginary exponents.
* The D13 small-span first variation has error $O(\omega |g(\omega)|^2+|g(\omega)|e^{-\pi\omega/2})$, giving its stated order. The equality $w_i(V_F)_i=\pi_i$ used in D13 to exhibit a biased independent witness generally fails.
* **Correction to D13 Claim 2's witness argument.** For identical rows $\pi$, put $m_\ell=\sum_j\pi_j^\ell$. Multiplication of a positive row $r$ by $(I-M_\ell)^{-1}$ adds $(\sum_i r_i)(\pi_j^\ell)_j/(1-m_\ell)$. Thus $w$ has the same strict order between unequal entries as $\pi$, and even $w_i/\pi_i>w_j/\pi_j$ when $\pi_i>\pi_j$, from the first increment onward. Meanwhile $V_F=\prod_{\ell\ge2}(1-m_\ell)\mathbf1$ and $V_G=0$. This proves the required strict inequality for every biased binary independent source. Both D13's density argument and the limiting biased witness for its $P_K$ family survive. For that family the products $u^K,u^{2K+1},u^{3K}$ fix the span, and $u^{2K+1}<1-v<u^{2K}$ makes the two phases unequal. The first harmonic of the mark difference is then nonzero by D13's rank-one argument. The starting-letter comparison in [1, Thm. 2] indeed says $O(1/m)$ with no nonlattice qualification. D12's constant-$q$ argument instead uses only $wV_F=1$, which holds.
* **D14.** For the compact-set argument the absolute Fourier bounds on the strip narrowed by $1/\omega$ are $O(\omega^{-3/2})$ for the oscillations and $O(\omega^{-1/2})$ for their derivatives. The fixed point in the strip narrowed by $2/\omega$ stays in a ball of radius $O(\omega^{-3/2})$ around $t$ because $\min_i t_i$ is uniformly positive. The Taylor remainder after the first variation is $O(\omega^{-2})$. Shifting the positive-frequency contour **down** gives the relative error $O_K(\omega^{-1/2})$ after division by $g(k\omega)$. Two factors within $1/8$ of one have product modulus at least $49/64$, leaving room for the $1/2$ bound. Bounded cycle costs and $d\ge d_0$ give finitely many lists of multiples. For two realizations the coboundary similarity and strict row sums force scale one, after which the Perron right vector forces equality. No uniform threshold near zero entries follows.
* For D14's sufficient condition the positive arc lies on a smooth balance curve because the derivative on zero-sum variations is invertible by the same contraction. The length identity for constant $B$ thus continues throughout the irreducible component. The boundary projection and rate extraction are detailed again below. At the length elimination step the isolated complementary fiber allows a ball avoiding solutions on its sphere even for independent nearby parameters. Proper mapping gives an analytic graph image. A singleton vertical fiber forces some defining equation nontrivial on that vertical line, hence a Weierstrass polynomial in the length variable. With empty complement avoid the isolated zeros of the total on the boundary arc and continue its log locally. The last derivative of the polynomial still identically zero after substitution has a successor nonzero on an open boundary interval by reflection and monicity. The existence of a positive point makes every matching imaginary intercept zero. Summing D14 (4) over a fundamental interval of rates gives D14 (6), contradicting that nonzero derivative. This proves the implication from proper-fiber discreteness. The rank and phase bounds in D14 use real directions in a space of dimension at most one, and its ternary example uses $\det P=-3/64$ and distinct odd ratios as claimed.

### Claim 2. A projected minimal system

Use $H=\{z:\Re z>0\}$ and D14's **limiting** balance functions $F_i(z)=z(e_i-T_i(\log z))$, with principal logarithm. Write $t$ for the common mean row of $T_i$. Fix a proper set $S_0$ of states. Its vectors $e_i-t$ are independent over $\mathbb C$ by strict positivity of $t$ outside $S_0$. On subsets $S\subseteq S_0$ allow any complex-linear map $Q$ to a finite-dimensional space for which $a_i=Q(e_i-t)$, $i\in S$, stay independent. Write $D_i=Q F_i$. Consider fibers
$$
\sum_{i\in S} D_i(z_i)=v,\qquad z\in H^S.                            \tag{2}
$$
This includes the required system with $Q$ the identity. D14 (2)–(3) give
$$
D_i(z)=a_i z-z\sum_{k\ne0}g(k\omega)\sum_j b_j
 e^{\mathrm i k\omega(c_i-c_j)}z^{\mathrm i k\omega},\quad
D_i''(z)=-d\sum_j\sum_{n\in\mathbb Z} b_j\lambda_{ijn} e^{-\lambda_{ijn}z},
\quad \lambda_{ijn}=e^{c_i-c_j+nd}.                               \tag{3}
$$
Here $j$ ranges over the alphabet only, $n$ over the integers, $b_j=Q\beta_j$ in D14 notation, $\omega=2\pi/d$ and $g(u)=\Gamma(1-\mathrm i u)/(\mathrm i u(1+\mathrm i u))$. The first series converges to the finite boundary by the $O(|k|^{-3/2})$ majorant there. In particular $D_i(0)=0$ by continuity, and $D_i(e^{Nd}z)=e^{Nd}D_i(z)$. In the second series local normal convergence and the bound $O(1/\Re z)$ follow by splitting the geometric rates at $1/\Re z$. Multiplying by $z$ and unfolding at $z=e^x$ recovers the differentiated first series, including zero mean since $\sum b_j=0$. Horizontal integration gives $D_i'=O(1+|\ln\Re z|)$ near finite boundary points.

Suppose some fiber is nondiscrete. Minimize $|S|$ among all such systems and targets. A positive-dimensional irreducible component $C$ is a relatively closed analytic curve, with every coordinate nonconstant. Indeed fixing one coordinate would leave positive dimension if the component had dimension at least two, or if that coordinate were constant. This contradicts minimality, by the local dimension theorem (or the rank theorem near a regular point with nonzero differential). We use the analytic-set facts in [3]. Among all minimizing curves maximize the number of unordered pairs with $z_i=u z_l$ identically, $u>0$ real. This is a finite integer optimization. Group coordinates on $C$ by
$$
z_i=u z_l+\mathrm i b,\qquad u>0,\quad b\in\mathbb R .
$$
It is an equivalence relation. A class is shifted if any such intercept is nonzero. All members of each class reach the imaginary axis together at a finite boundary point.

### Why every finite boundary point involves a shifted class

There is at least one finite boundary point. Otherwise the positive harmonic function $\sum_i\Re\sqrt{z_i}$ has compact sublevel sets on $C$ since $\Re\sqrt z\ge\sqrt{|z|/2}$. Its minimum forces constancy along local branches and hence on $C$, contradicting the impossibility of a compact analytic curve in affine space.

Suppose there is a finite boundary point with no shifted class on the imaginary axis. Choose such a point $p$ with the fewest imaginary coordinates $I$, and let $J=S\setminus I$. In a small neighborhood all $J$ coordinates stay interior. Thus no boundary point there can have a nonempty proper subset of $I$ as its imaginary coordinates. This local minimality suffices for D14's projection argument.

In detail, enclose $p_J$ in a small closed ball inside $H^J$ isolating its fiber at the limiting target $v-\sum_I D_i(p_i)$, possible by minimality. Its sphere remains free of solutions for nearby targets. Project the portion of $C$ in the ball over a neighborhood $U$ of $p_I$ to $U\setminus(\mathrm i\mathbb R)^I$. This projection is proper by the sphere exclusion and local minimality, and finite by compactness of the fibers. For $J$ empty it is inclusion. Remmert [3, II (8.8)] gives an analytic curve there. The continuation theorem [4, Thm. 7.5] applies to the closed totally real linear plane in $U$. On a normalized local branch of the continuation accumulating from the image, the inverse image of that plane lies on finitely many arcs where a nonconstant coordinate has zero real part, by its local power normal form. Other real parts vanish along each arc identically or at isolated points. The image occupies whole connected pieces off the plane near the center by closedness and analytic continuation on the smooth branch. An occupied piece borders a common arc, since occupancy of a full punctured disc would contradict the minimum principle. Straightening at a regular arc point yields a half-disc parametrization $f_i(\zeta)$ of the projected coordinates, imaginary on the diameter and with $f_i'(\mathrm i y)>0$ by the boundary point lemma. The image values have lifts in the ball. We need no boundary parametrization in $J$.

Write $Y(\zeta)=v-\sum_I D_i(f_i(\zeta))$. This belongs to the local analytic image $X$ of $\sum_J D_j$ at $p_J$, using the same sphere and proper mapping argument for varying targets. For $J$ empty use $X=\{0\}$. Shrink the half-disc so all values lie in one neighborhood with defining equations for $X$.

Divide $I$ into its classes $A$. By our boundary assumption each has $f_i=u_i f_A$ with $u_i>0$ and a representative $f_A$. For each class form the vectors
$$
n_{A,r}=\sum_{i\in A,j:\ \ln u_i+c_i-c_j\equiv r\bmod d} u_i b_j
$$
for the finitely many resulting residues $r$. Let $N$ span all these vectors. The nonlinear part of $\sum_I D_i(f_i)$ takes values in $N$ by (3).

For **any** holomorphic $P_0$ near the data with $P_0(Y)=0$ on the half-disc, its differential at $Y$ annihilates $N$ there. To see this, at a diameter point $\zeta_0$ put $r_i=f_i'(\zeta_0)>0$. Discard the countable set where two rates $r_i\lambda_{ijn}$ coincide without agreeing identically along the arc. Identical agreement integrates to the affine relation on the projection and hence on $C$ by irreducibility, since the half-disc lifts on a non-discrete set. Thus all matches are within one class, and $\lambda_{ijn}f_i$ is identical for equal rates. Differentiate twice at $\zeta_0+\epsilon t'$, $t'>0$, with $\epsilon=e^{-Ld}$, $L\to\infty$, and multiply by $\epsilon$. All first-derivative products vanish in the limit by the logarithmic bound. Reindex $n$ by $n+L$ and pass to a simultaneous converging subsequence for the unit phases $e^{-\lambda_{ijn} f_i(\zeta_0)/\epsilon}$. The remaining terms, up to a common factor, are
$$
\sum_{i,j,n} dP_0(Y(\zeta_0))[b_j] r_i^2\lambda_{ijn}\theta_{ijn}
                     e^{-r_i\lambda_{ijn}t'}=0 .
$$
The dominating series uses $\lambda_{ijn}e^{-r_i\lambda_{ijn}t'/2}$ for each $t'>0$ and the same phases work for all $t'$. Each combined coefficient vanishes by weighting the atomic measure by $e^{-\mathrm{rate}}$ and using polynomial density after the substitution $x=e^{-\mathrm{rate}}$. Dividing by common rate, phase and representative derivative leaves exactly $dP_0[n_{A,r}]=0$. Continuity and reflection of zero boundary values give the interior identity.

Apply this argument recursively to the directional derivatives of every defining equation of $X$ along a basis of $N$. Taylor expansion shows $Y(\zeta)+n\in X$ for all small $n\in N$, uniformly near any fixed interior parameter $\zeta_*$. In particular we may cancel the **variation** of the nonlinear part since $\zeta_*$, obtaining in $X$ the points
$$
Y(\zeta_*)-\sum_I a_i(f_i(\zeta)-f_i(\zeta_*)).
$$
These are nonconstant by independence. For empty $J$ this is impossible. Otherwise quotient the target by the span of the $a_i$ for $i\in I$. The remaining means are still independent, and lifts of these uncountably many distinct points give a nondiscrete smaller fiber (a discrete subset of a second countable space is countable). This contradicts minimality. This argument also handles $N=0$ and singularities of $X$.

### Why one shifted class cannot suffice

Assume there is only one shifted class. Let $z$ be a representative coordinate and write $w=(w_i)_{i\in S}$ for the whole tuple including $z$. Every finite boundary point has $\Re z=0$. This property persists on any positive dilation of $C$.

Here is the comparison principle we use on these curves. A bounded-above harmonic expression in the coordinates, continuous up to finite boundary, cannot be positive inside a relatively open part if it is nonpositive on the finite frontier including ambient boundary points. Indeed add
$$
\epsilon\sum_i \left(\left|\frac{w_i}{1+w_i}\right|^2-1-\Re\sqrt{w_i}\right).
$$
This tends to $-\infty$ at infinity for fixed $\epsilon>0$, stays nonpositive, and rules out an interior maximum on every nonconstant local normalized branch by the strict mean inequality for a nonconstant holomorphic coordinate transformed by $w\mapsto w/(1+w)$. Let $\epsilon\downarrow0$. For use as barriers put
$$
b_R(w)=2\left(1-\Re\frac{R}{R+w}\right).
$$
On $\overline H$ it is nonnegative and at least one for $|w|\ge R$, by direct multiplication.

Fix a point $w^0$ on $C$. For arbitrarily large $T=e^{Ld}$ one can find points with $\Re z=T$ and all $|w_i|<K T$ for one fixed $K$. Otherwise compare $\Re z/T$ with $\sum b_{KT}(w_i)$ on $\Re z<T$. The comparison holds on the finite frontier, yet fails at $w^0$ for large $T$ if $2\sum_i\Re w_i^0/K<\Re z^0$, since $T b_{KT}(w_i^0)\to2\Re w_i^0/K$. This proves existence for every sufficiently large such $T$.

Among all finite limits $p$ of points $w^{(L)}$ on $T^{-1}C$ along subsequences $L\to\infty$ with $p_z\in H$, choose one with the most imaginary coordinates $E$. Such limits exist by the preceding bound. Set $A=S\setminus E$. We next show that there are uncountably many such limits with the same coordinates $p_E$.

Choose a small circle about $p_z$ with closed disc inside $H$. Take a continuous function on the circle between zero and one, positive somewhere. Its harmonic extension $u$ has $u(p_z)>0$. On the portion of $T^{-1}C$ over the open disc compare $u(z)$ with
$$
\sum_{i\in A} b_R(w_i)+\sum_{i\in E} b_{\delta_L}(w_i-p_i),
\qquad
\delta_L=\sqrt{\max_{i\in E}|w_i^{(L)}-p_i|},
$$
omitting the second sum if $E$ is empty. At the chosen points the second sum tends to zero and the first is smaller than $u(p_z)/2$ for large fixed $R$ and large $L$. The comparison must fail somewhere on the circle, because no finite boundary with $z$ in this closed disc is possible. Thus for each large $L$ there is a point above the support with all $A$ coordinates bounded by $R$ and all $E$ coordinates within $\delta_L$ of their targets. A convergent subsequence gives a limit over the support with coordinates $p_E$.

To get **uncountably many** limits we need a common bound for several choices of boundary data. For each fixed $R$ the attainable circle positions with $E$ fixed and $A$ bounded by $R$ are compact (use a diagonal subsequence). If their countable union over positive integer $R$ had measure zero, choose an open neighborhood on the circle of the compact set for a large fixed $R$ of normalized length below $1/4$. Use continuous boundary data supported outside this compact set, vanishing on a smaller neighborhood of it and equal to one outside the open neighborhood. Its center value is at least $3/4$. Choose $R$ in advance so the first barrier sum at the chosen points is eventually less than $1/4$. The preceding comparison now gives a limit outside that compact set with the same bound $R$, impossible. Thus the positions have positive measure. By maximality of $E$, all remaining coordinates of every such limit are interior.

Scaling (2) divides its right side by $T$ by (3). The limit tuples therefore give uncountably many solutions on $H^A$ of
$$
\sum_{i\in A} D_i(w_i)=-\sum_{i\in E}D_i(p_i).
$$
Minimality forces $E$ empty. Every original proportionality persists, and **every shifted pair now has zero intercept** since its intercept was divided by $T$. Impose these finitely many linear relations on the limiting zero fiber. The resulting analytic set is uncountable, hence has a positive-dimensional component. By minimality every positive-dimensional component of the ambient fiber is a curve, so some such curve satisfies all the imposed relations by the identity theorem and local finiteness of components. It has strictly more proportional pairs, a contradiction.

There must therefore be at least two distinct shifted classes, each with at least two members. This is impossible for $|S_0|\le3$. Every proper subset for $s\le4$ has size at most three, proving Claim 2 by Claim 1.

### Claim 4. Two pairs and the arithmetic of their shifts

Suppose $s=5$ in the lattice case and suppose some proper unprojected fiber is nondiscrete. By Claim 2 it must have four coordinates. Use this four-element set as $S_0$ in the minimization above, allowing only $Q=\mathrm{id}$ at full size and arbitrary admissible projections on smaller sets. All reductions in the proof project only onto smaller systems. Thus the minimizing curve has size four, with two shifted classes of two members each. Moreover, **each class occurs alone at some finite boundary point**. Otherwise one class would occur at every finite boundary point, and the rescaling proof would apply to its representative, removing all shifts at once.

Call the classes $A,B'$ and, for $A=\{i,l\}$, write
$$
H_A(z)=D_i(z)+D_l(u z+\mathrm i b),\qquad u>0,\quad b\in\mathbb R\setminus\{0\},
\qquad a_A=a_i+u a_l.
$$
Use analogous notation for $B'$. The two mean directions are independent. Neither $H_A$ nor $H_{B'}$ can be constant, and if either has image in an affine line then its mean direction is parallel to that line. Indeed $H_A(e^{Ld}x)/e^{Ld}\to D_i(x)+D_l(ux)$ for $x>0$ by (3). Dividing by $x$ and averaging over a log-period gives $a_A$. Also, if one image lies in a line then the other lies in a parallel line by $H_A(z)+H_{B'}(w)=v$ on the curve and the one-variable identity theorem, impossible by independence.

At a contact of $A$ alone the projection argument gives an open half-disc in the representative variable $z$ with diameter on the imaginary axis (use the inverse function theorem on its parametrization). Throughout it $Y(z)=v-H_A(z)$ belongs to a one-dimensional local analytic image $X$ of $H_{B'}$ near the limiting interior coordinate. Indeed the complementary pair still satisfies its affine relation. Its representative can be confined to a small disc isolating the limiting preimage, and the image near the target is analytic by proper mapping as above. Choose the projection neighborhood small enough for the lifts to stay in this disc.

Write $Q_0=e^d$ and group (3) by distinct rates $\lambda=r Q_0^n$, $1\le r<Q_0$, using only finitely many $r$. Then
$$
H_A''(z)=-d\sum_{r,n}\lambda C_{r,n}e^{-\lambda z},\qquad
C_{r,n}=B_r+u B'_r\exp(-\mathrm i b r Q_0^n/u).
$$
Here $B_r$ sums $\beta_j$ with $c_i-c_j\equiv\ln r\pmod d$, and $B'_r$ uses $\ln u+c_l-c_j$ instead. Both vectors are real. The factor $u$ follows from two derivatives and the change of rate by $u$.

**Extraction at a smaller amplitude.** There cannot be a $0<\rho\le1$ with all $C_{r,n}=O(\rho^n)$ as $n\to+\infty$ and $\limsup_n\|C_{r_*,n}\|/\rho^n>0$ for some $r_*$. To prove this put $\eta=-\log_{Q_0}\rho$ and choose an integer $m>1+\eta$, $m\ge2$. Fix a subsequence $L\to\infty$ along which $C_{r_*,L}/\rho^L\to V\ne0$. For any defining equation $P_0(Y)=0$ differentiate $m$ times at $z=z_0+Q_0^{-L}t'$, with $z_0$ on the diameter and $t'>0$, and divide by $Q_0^{(m-1-\eta)L}$. For $1\le k\le m$ we have
$$
H_A^{(k)}(z)=O_{t'}\left((1+L)Q_0^{\max(0,k-1-\eta)L}\right)
$$
by splitting the series at $n=0,L$ for $k\ge2$ and using the logarithmic bound for $k=1$. Every product involving at least two derivatives with orders summing to $m$ has strictly smaller total exponent than $m-1-\eta$ (subtract $1+\eta$ for each positive exponent and omit all other orders). Hence only the linear differential acting on $H_A^{(m)}$ remains.

Reindex $n=L+j$ and take further simultaneous limits of $C_{r,L+j}/\rho^L$ and the unit phases $e^{-r Q_0^{L+j}z_0}$. This is justified by the summable majorant $O((r Q_0^j)^{m-1}\rho^j e^{-r Q_0^j t'})$ for all integer $j$, since the coefficient bound also holds for negative indices. The Laplace uniqueness argument above isolates $(r_*,0)$, giving $dP_0(Y(z_0))[V]=0$. The vector $V$ was fixed before choosing $z_0$. Reflection and iteration for directional derivatives give $Y(z)+\tau V\in X$ for all small $\tau$ at any fixed interior $z$. Uncountably many distinct points of a line therefore lift into the representative disc for $H_{B'}$. The identity theorem forces its whole image into that line, a contradiction. This proves the extraction assertion.

Taking $\rho=1$ first shows that all $C_{r,n}\to0$. Thus the two lists of nonzero grouped vectors match in support and $\|B_r\|=u\|B'_r\|$. They are permutations by translation of residues, so $u=1$ by summing norms. They cannot both vanish identically since (3) would then be linear. For each nonzero pair the exponential converges to a sign, since its scalar limit multiplies a nonzero real vector to another real vector.

**Exact cancellation.** The number $Q_0$ is algebraic. Write $p_{ij}=Q_0^{-k_{ij}}r_j/r_i$ with integer $k_{ij}$ and $r_j=e^{-c_j}$. Then $\det(I-(x^{-k_{ij}})_{ij})$ vanishes at $Q_0$ and tends to one at infinity, since each nonempty collection of disjoint directed cycles has positive total exponent. For a nonzero matched pair put $\delta=br/(\pi u)\ne0$ with $\pi$ the circle constant. The nearest integers $m_n$ to $\delta Q_0^n$ have errors $E_n=\delta Q_0^n-m_n\to0$ and eventually fixed parity. Apply the integer minimal polynomial of $Q_0$ as a forward-shift operator to $m_n$. The result is integral and tends to zero, hence is eventually zero. Thus the errors satisfy that recurrence too. Its distinct nonzero roots give, for all large $n$, a finite sum $E_n=\sum_\mu d_\mu\mu^n$ by Vandermonde inversion. Only $|\mu|<1$ can occur with nonzero coefficient, since the same inversion on consecutive errors bounds each $d_\mu\mu^n$ by a constant times their maximum modulus.

If any errors persist, take $\rho$ to be the largest modulus of an active root across the finitely many matched pairs. All errors are $O(\rho^n)$ and at least one is not $o(\rho^n)$ by the same inversion. Since parity is fixed and the limiting terms cancel, the norms of the corresponding $C_{r,n}$ are comparable to $|E_n|$ for large $n$. This contradicts the extraction assertion. Therefore $\delta Q_0^n$ is eventually exactly integral. Consecutive ratios make $Q_0$ rational, and a reduced denominator greater than one would require one fixed nonzero integer $m_N$ to be divisible by arbitrarily high powers of that denominator. So $Q_0$ is an integer.

The positive eigenvector $(r_i)$ of the rational matrix $(Q_0^{-k_{ij}})$ at eigenvalue one can now be normalized to coprime integers by simplicity. Reducing $r_i=\sum_j Q_0^{-k_{ij}}r_j$ modulo $Q_0-1$ gives $r_i\equiv\sum_j r_j$ for all $i$, so $Q_0-1$ divides $4r_i$ for every $i$ and hence divides four. Thus $Q_0=2,3,5$. All are prime. The translation $c_l-c_i$ permutes a nonempty finite residue support, so it has finite order modulo $d$. A rational ratio $r_i/r_l$ whose positive integer power is a power of a prime $Q_0$ must itself be an integral power of that prime by unique factorization. Hence $c_i=c_l\pmod d$. Now $B_r=B'_r$, requiring limit sign $-1$, impossible for $Q_0=2$ because eventual integer phases $m_n$ would become even. Repeating the argument at the other contact gives equal phases within both pairs. At most three phases remain.

The same argument gives two geometric facts in the remaining case. Both $H_A,H_{B'}$ extend to entire functions, since their second derivatives now have no sufficiently large rates and the tails at zero converge normally on every compact set. Neither the unshifted map $H_A^0(z)=D_i(z)+D_l(z)$ nor its counterpart $H_{B'}^0$ can have image in any affine complex line. In fact, $H_A^0(0)=0$ by continuity. If the image were in a line through zero, averaging $H_A^0(x)/x$ over a log-period would place $a_A$ in it. Projecting $(H_A^0)''$ modulo that line and applying Laplace uniqueness would also put every $2B_r$ in the line, since $u=1$ and the two phases agree. By (3) the nonlinear part of the shifted $H_A$ would then take values in that same line, leaving only a constant translation. This contradicts the nonlinearity of the image proved above. Interchanging the pairs proves the second assertion.

### Exclusion of the remaining entire case

Locally abbreviate $H_A,H_{B'}$ as $A,B$ and their unshifted versions as $A_0,B_0$. Here $B$ denotes a pair sum only. We have $A(z)+B(w)=v$ on the curve. Also $A(Tz)/T\to A_0(z)$ and $B(Tw)/T\to B_0(w)$ locally uniformly on $\overline H$ along $T=e^{Ld}$, by dilation and continuity.

In $B''$ the surviving positive frequencies are bounded above and nonempty, a finite union of subsets of geometric sequences. Let $\lambda$ be the greatest, with coefficient $b\ne0$. Take a linear functional $\ell$ killing $b$ such that both $\ell A_0$ and $\ell B_0$ are nonconstant. Each constancy condition cuts out a proper subspace of this annihilator by the preceding nonlinearity, and a union of two proper subspaces cannot exhaust it. Fix $0<\mu<\lambda$ above every smaller surviving frequency. For $x\ge0$ and real $y$,
$$
B(-x+\mathrm i y)= B(\mathrm i y)-x B'(\mathrm i y)
 +\lambda^{-2} b e^{-\mathrm i\lambda y}(e^{\lambda x}-1-\lambda x)
 +O(x^2 e^{\mu x}).
$$
Indeed the coefficients in $B''$ are absolutely summable, so this follows by integrating twice. Here $B(\mathrm i y)=O(1+|y|)$ by (3) and continuity, and $B'(\mathrm i y)=O(1+\log(2+|y|))$ by integrating on the imaginary axis and summing $O(\min(1,\nu|y|))$ per frequency $\nu$ with coefficient $O(\nu)$. Consequently if $|w|\le CT$ and $B(w)=O(T)$ for fixed $C$, then $x=\max(0,-\Re w)$ satisfies $e^{\lambda x}=O(T)$. Absorb the remainder for large $x$ and use $x\log(2+T)\le\epsilon e^{\lambda x}+O_\epsilon(\log^2(2+T))$. Thus every limit $w/T\to u$ has $\Re u\ge0$, and
$$
\ell B(w)/T\to\ell B_0(u).
$$
For $u$ interior one has convergence even without $\ell$.

Choose $1<r<2$ so $\ell B_0$ never vanishes on the closed right semicircle of radius $r$. Interior zeros are countable and the two boundary traces have closed nowhere dense zero sets on the radius interval by reflection and nontriviality. Apply Baire's theorem. The preceding limit argument by contradiction gives a constant $c>0$ such that on the **full** circle $|w|=rT$ we have $|B(w)|\ge cT$ for all sufficiently large such $T$.

Take $R=e^{Nd}$ large and $T=K R$ with a fixed sufficiently large power $K$ of $e^d$. For $z\in H$, $|z|<2R$, continuity and scaling give $|v-A(z)|\le C_1R<cT$. Thus in this half-disc the analytic set $A(z)+B(w)=v$, $|w|<rT$, projects properly to $z$, with no loss through the imaginary $w$-axis because $B$ is entire. The image contains an open set from the original curve, so is the full half-disc by proper mapping. For each fixed $z\in H$, $|z|<1$, lift $Rz$ and pass to a subsequential limit of $w/R$. The same estimates give either
$$
A_0(z)+B_0(u)=0,\quad u\in H,
\qquad\text{or}\qquad
\ell A_0(z)=-\ell B_0(\mathrm i y),\quad |y|\le rK.
$$
The second alternative covers only a planar null set of $z$. Indeed the boundary trace has modulus of continuity $O(h(1+|\log h|))$ on bounded intervals by integrating the logarithmic derivative estimate for (3) on a path at depth $h$. Its image has area zero by covering with intervals of length $h$. Take local holomorphic inverses off the discrete critical set of the nonconstant $\ell A_0$. The first alternative therefore gives uncountably many solutions in $H^2$. As in the rescaling argument, this gives a curve in the zero fiber retaining both pair relations with their shifts erased, contradicting maximality. This excludes the last four-coordinate failure.

Claim 4 follows by the proper-fiber criterion in Claim 1.

## Verification

For Claim 3 take $r=(1,3,5,7)$ and
$$
p_{ij}=2^{-k_{ij}}r_j/r_i,\qquad
K=\begin{pmatrix}
1&7&7&4\\
-1&6&6&3\\
-1&1&3&3\\
-1&2&1&2
\end{pmatrix}.
$$
The exact checker below gives positive stochastic rows and determinant $-13/1024$. The first loop has cost $\ln 2$ and every cycle cost is its integer multiple by telescoping. No two $c_i=-\ln r_i$ coincide modulo $d=\ln 2$ at any positive harmonic, since a nontrivial ratio of distinct odd integers has no positive integer power equal to a power of two. Full rank makes the left nullspace of $V_G=U^{-1}(P-I)P$ exactly the span of $w=\pi U$. Thus $\sum_j e^{-\mathrm i k\omega c_j}\beta_j\ne0$ for every $k>0$. A constant $q$ would equal $t$ by averaging and would force $\sum_i t_i e^{\mathrm i k\omega(c_i+\ln t_i)}=0$ for all such $k$. Simultaneous approximation gives a subsequence tending to one instead. Claim 2 gives genuine oscillation. This example exceeds the earlier universal alphabet, rank and phase cutoffs. The earlier compact-set result supplies no explicit span threshold here.

I reran D13's inline Python (1,584 exact checks) and D14's [ternary checker](code/ternary_stack_check.py) (132 exact checks). Run `python3 -B attempts/lempel-ziv-redundancy-markov/code/verify_lz_audit.py` from the root for the [independent checker](code/verify_lz_audit.py). It grows the law of entire occupied trees by frontier probabilities up to six keys for all four starts. It compares depth and all four mark expectations after the Poisson finite-difference transform against the derivative recurrence for orders two through six, giving 100 exact checks. These use integer and rational arithmetic, with no rounding. Neither these finite checks nor this written audit constitute formal verification of the analytic proof.

## Dead Ends

A direct translation argument at a shifted class fails because matched frequencies can have different phases at the boundary. The comparison proof only needs one coordinate whose real part vanishes at **every** finite boundary point. With two shifted classes different classes may cover different parts of the boundary. Replacing that coordinate by the sum of the two real parts fails the boundary inequality. For two shifted pairs the higher derivative argument forces eventual exact cancellation, but then the aggregated second derivatives extend to entire functions and boundary extraction gives no further information. The expanding-circle argument bypasses that loss for five states. With larger classes at six or more states the cancellation condition may involve three or more phases, and the two-term recurrence argument does not apply as written. Failure of the projected criterion would itself give no example of constant $B$.

## Novelty Check

I searched “Markov sources redundancy LZ78 Lempel Ziv 2026 periodic term”, “Lempel Ziv 78 Markov redundancy periodic fluctuation erratum 2025 2026”, “Jacquet Szpankowski Markov sources journal version” and “analytic sets totally real plane reflection Dumas Chirka”. The closest primary LZ result I located is [1], explicitly binary. Its Corollary 7 uses $m(\log_2 m+1)$, differing at the target scale by $m/\ln 2+O(\ln m)$ bits from the binary factorial length. Its periodic expressions do not settle noncancellation after balancing. I found no published counterpart of the projected-fiber reduction, the five-state criterion, or a later correction superseding the specific starting-state comparison. This is a limited search. I also searched for algebraic powers approaching integers and Pisot recurrences. The elementary recurrence argument is included for completeness. The advances over D14 are the boundary translation and rescaling proof for four states and the higher derivative extraction and entire-function argument for five states.

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** for a combined draft of the general asymptotic, small-span theorem and five-state classification, pending formalization and adversarial review. Provisional scores are **Correctness 4/5**, **Novelty 4/5**, **Significance 4/5**, **Exposition 4/5**. The analytic-set and renewal arguments require formal verification. The corrected independent-source witness above must replace D13's equality. No validation is claimed.

**Strongest Case for Rejection.** The final extension in isolation covers two additional alphabet sizes, and the locally finite exception theorem offers no computable compact-set cutoff as stated. A paper should justify the entire chain from the exact parser to the noncancellation theorem, including the care needed with the binary comparison in [1]. The general positive-matrix classification remains unresolved. The grounds for a full paper are the combined explicit formula for all finite alphabets, the removal of all small-span genericity assumptions and the arbitrary-span noncancellation method.

## References

* Prior attempts [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md), [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md).
* [1] P. Jacquet and W. Szpankowski, [Analysis of Lempel-Ziv’78 for Markov Sources](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.15/LIPIcs.AofA.2020.15.pdf), AofA 2020, LIPIcs 159, article 15. Checked the published binary restriction, tail convention, Theorem 2, Theorem 6 and Corollary 7.
* [2] S. Janson, [Renewal theory in analysis of tries and strings](https://arxiv.org/pdf/0912.2174), Dec. 11, 2009 author preprint, Appendix A, Theorem A.7 (A.11), (A.13). Journal bibliographic record in Theor. Comput. Sci. 416, pp. 33–54, 2012. The theorem numbering here refers to the checked preprint.
* [3] J.-P. Demailly, [Complex Analytic and Differential Geometry](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf), lecture notes, Ch. II, §§4–5 on irreducible components and compact analytic subsets, §8 (8.8) on proper mapping.
* [4] D. Dumas, [Skinning maps are finite-to-one](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6805-11511_2015_Article_129.pdf), Acta Math. 215, pp. 55–126, 2015, published version, §7.4, Theorem 7.5 on p. 110, the continuation theorem attributed there to Chirka and Alexander.
