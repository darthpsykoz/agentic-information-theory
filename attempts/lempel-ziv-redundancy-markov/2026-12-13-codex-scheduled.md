---
problem: lempel-ziv-redundancy-markov
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every binary transition matrix in an open dense set, I prove that scaled LZ78 redundancy oscillates for all sufficiently small-span lattice sources in its neighborhood. An explicit sequence of dependent sources has varying phrase-start proportions and oscillating redundancy. Its stack mark frequencies also give a counterexample to the initial-state comparison in Jacquet and Szpankowski's Theorem 2.

## Approach

I start from the stack and Markov renewal representation in [the previous attempt](2026-12-12-codex-new-r1-e.md). Grouping the Fourier contributions of all insertion paths by their terminal states gives an exact formula with one matrix product and finitely many state phases. This makes it possible to bound the effect of the phase-dependent fixed point on the first harmonic.

## Notation

Use natural logarithms. Write $s$ for the alphabet size, $P=(p_{ij})$ for its positive transition matrix, $\pi$ for its stationary row, $a_{ij}=-\ln p_{ij}$, $h_i=\sum_j p_{ij}a_{ij}$, and $h=\sum_i\pi_i h_i$. Put $b$ for the column with $(I-P)b=(1-h_i/h)_i$, $\pi b=0$. The cycle costs are either nonlattice or generate $d\mathbb Z$ for a maximal span $d>0$. In the second case choose phases $c_i$ with $a_{ij}\equiv c_j-c_i\pmod d$ and put $\omega=2\pi/d$. For a function of period $d$, the $k$th coefficient uses the convention $d^{-1}\int_0^d f(x)e^{-\mathrm i k\omega x}\,dx$.

In the previous attempt, $A_i(x)$ and the probability rows $T_i(x)$ are respectively the limiting centered depth and mark profiles for a Poisson stack. Its phrase-start distribution $q(x)$ and length correction $B(x)$ obey
$$
q(x)=\sum_i q_i(x)T_i(x+\ln q_i(x)),\qquad
B(x)=\sum_i q_i(x)[\ln q_i(x)+hA_i(x+\ln q_i(x))].
$$
The resulting scaled redundancy is
$$
\rho_n\log_2 n
=\frac{h}{(\ln 2)^2}
 \left[\ln s-1-B\left(\ln\frac{nh}{\ln n}\right)\right]+o(1).             \tag{1}
$$

Define $M_v=(p_{ij}^v)$ and the ordered product
$$
U(\sigma)=\prod_{\ell=2}^\infty (I-M_{\ell+\sigma})^{-1}
$$
in increasing order of $\ell$ from left to right. Set
$$
w=\pi U(0),\qquad
(V_F,V_G)=U(0)^{-1}(\mathbf 1,(P-I)P).
$$
The vector $V_F$ has one entry per state, and $V_G$ has one row per state and column per mark. Use $t$ for the common mean row of the mark profiles, $A_*$ for the common mean of $A_i-b_i$, and $\langle r_{ij}\rangle=\sum_{ij}\pi_i p_{ij}r_{ij}$ for the stationary edge mean. In the nonlattice case the means denote the constant values.

## Claims

1. **[proved]** For every finite alphabet the zero-frequency terms are given by
   $$
   ht=\pi U'(0)V_G+\langle a_{ij}P_{j*}\rangle,\qquad
   hA_* = \gamma-1+\pi U'(0)V_F
      +\langle a_{ij}(1-b_j)+a_{ij}^2/(2h)\rangle,                         \tag{2}
   $$
   with $\gamma$ Euler's constant. Both are real-analytic functions of $P$ on the positive stochastic matrices. For $k\ne0$, write $D_k=\operatorname{diag}(e^{\mathrm i k\omega c_i})$ and
   $$
   g(u)=\frac{\Gamma(1-\mathrm i u)}{\mathrm i u(1+\mathrm i u)} .
   $$
   The matrix of $k$th coefficients of $(hA,T)$ is
   $$
   g(k\omega)D_k\mathbf 1\ wD_k^{-1}(V_F,V_G/h).                         \tag{3}
   $$
2. **[proved]** Uniformly on compact subsets of positive stochastic matrices as $d\downarrow0$,
   $$
   B(x)=B_0+2\Re\{g(\omega)Q_1E_1 e^{\mathrm i\omega x}\}
          +O\bigl(|g(\omega)|e^{-\pi\omega/2}\bigr),                       \tag{4}
   $$
   uniformly in $x$, where
   $$
   \begin{aligned}
   B_0&=hA_*+\sum_i t_i(\ln t_i+hb_i),\
   Q_k&=\sum_i t_i e^{\mathrm i k\omega(c_i+\ln t_i)},\
   V&=V_F+V_G(b+\ln t/h),\
   E_k&=wD_k^{-1}V .
   \end{aligned}
   $$
   Here $\ln t$ in the matrix product is an entrywise column. For binary matrices with $t_0\ne t_1$ and $|w_0V_0|\ne |w_1V_1|$, every sufficiently small-span lattice source in a neighborhood has nonconstant $B$. These two inequalities hold on an open dense set of binary matrices. Binary sources for which the limit in the problem exists and binary sources for which it fails are both dense in the positive binary transition matrices.
3. **[proved]** For a binary lattice source, $q$ is constant exactly when the rows of $P$ coincide, both phases coincide, or $t_0=t_1$ and the two phases differ by $d/2$. For every $K\ge1$, let $v_K\in(0,1)$ be the unique root of
   $$
   (1-v)(1-v^{2+1/K})=v^3,
   $$
   and let $P_K$ have diagonal $(v_K,v_K^{2+1/K})$. These sources have $q$ nonconstant, and for all sufficiently large $K$ their scaled redundancy has no limit. For each $K$, the expected stack mark proportions for the two starting states differ by a term that does not tend to zero, contrary to the $O(1/m)$ comparison in Theorem 2 of [1].

## Details

### The representation behind (1)

Here are the checks on the prior representation used below. Let $Y_i(z)=(F_i(z),G_i(z))$ denote expected total phrase depth and mark counts in a stack of independent Markov strings starting at $i$, with a Poisson count of mean $z$. Depth includes the first symbol and a mark is the symbol immediately following the new node. The one-extra-key recursion obtained by Poisson splitting is
$$
F_i'+F_i=1+z+\sum_j F_j(p_{ij}z),\qquad
G_i'+G_i=P_{i*}+\sum_j G_j(p_{ij}z).
$$
The expected depth of one more insertion among $m$ keys is $O(\ln(m+2))$ by the bound $mp_*^{r-1}$ on a match of depth $r$, with $p_*=\max_{ij}p_{ij}<1$. Consequently $F_i'=O(\ln(2+z))$, and $G_i'$ is bounded. In the coordinates $x=\ln z$, take $u=Y/z$, $(Lf)_i(x)=\sum_jp_{ij}f_j(x-a_{ij})$, and a continuous interpolant $J$ equal to $(1,P_{i*})$ for $x\le0$ and $(x/h+b_i,0)$ for $x\ge1$. Then $(I-L)(u-J)$ is continuous and decays exponentially at both ends, allowing a polynomial factor at $+\infty$. Iterating $L$ and applying renewal at returns to each state gives
$$
u_i(x)=(x/h+A_i(x),T_i(x))+o(1).
$$
The return cost to state $j$ has mean $h/\pi_j$ by the return occupation identity. Its arithmetic group is the directed-cycle cost group, because every closed walk is a sum of cycles and any cycle can be inserted into a round trip from $j$. First-hit costs from $i$ to $j$ are $c_j-c_i$ modulo $d$. Thus the renewal operator on an exponentially decaying continuous reward $f$ is $h^{-1}\sum_j\pi_j\int f_j$ in the nonlattice case and
$$
\frac{d}{h}\sum_j\pi_j\sum_{\ell\in\mathbb Z} f_j(x+c_i-c_j+\ell d)
$$
in the lattice case, up to $o(1)$ as $x\to\infty$. This uses the ordinary key renewal theorem [2, Thm. A.7] after the first hit. Bounded rewards summed over renewal epochs are uniformly dominated here by a summable exponential envelope, since the minimum step is positive. Coupling the Poisson and fixed key counts incurs $O(\sqrt m\ln(m+2))$ expected depth error and $O(\sqrt m)$ expected mark error.

The single text can be parsed by taking the next unused key from the stack selected by the previous mark. In this coupling the stack usage row and aggregate mark row differ in $\ell^1$ by at most two. The previous attempt's simultaneous concentration applies to all stack prefixes of size at most $m$. For capped depth and expected mark counts, removing one key removes exactly one occupied node, by inclusion of the two trees through subsequent insertions. Actual marks differ from their conditional row sums by a bounded martingale. A logarithmic cap gives polynomially small failure probability of arbitrarily high order by the pair match bound. These estimates justify substituting the adaptive stack sizes in the fixed-count expectations. The lower bound $\epsilon=\min p_{ij}$ holds entrywise for every expected mark increment. Subtracting a common mass-$s\epsilon$ row in the comparison of two stack usage rows gives the stated fixed point a contraction factor at most $1-s\epsilon$ in $\ell^1$. In particular $q_i(x),t_i\ge\epsilon$. The length of the first $m$ phrases is $m[\ln m+B(\ln m)+o(1)]/h$ with simultaneous concentration at the two deterministic counts used in the inversion. Since completed phrases are counted at equality, inversion and Stirling's formula for $\ln(m!)+m\ln s$ give (1). The phase in (1) has vanishing increments and tends to infinity.

### Claim 1. Product formulas

For $C=Y''$, the recursions give $C(0)=(\mathbf 1,(P-I)P)$ and
$$
C_i'+C_i=\sum_j p_{ij}^2 C_j(p_{ij}z).
$$
Thus $(-1)^m C^{(m)}(0)=U(m)(V_F,V_G)$. The product converges locally normally near $\sigma=0$ and for $\Re\sigma\ge0$, since $\|M_\ell\|_\infty\le p_*^{\ell-1}$ for real $\ell\ge1$ and the same exponential bound with a changed constant holds locally for complex entries and exponents near the indicated sets. In particular the product is real-analytic in the positive matrix entries on the stochastic domain. Its value at zero is invertible, with inverse the limit of the products of $(I-M_\ell)$ in reverse order.

Expanding the inverses by geometric series gives a sum over paths of real row weights $W_{ir}$ with rates $r$ equal to products of path probabilities. The empty path has rate one. With multiplicities retained,
$$
C_i(z)=\sum_r W_{ir}e^{-rz},\qquad \sum_r\|W_{ir}\|r^{-1/2}<\infty .
$$
The weighted bound follows from the product of geometric bounds for $M_{\ell-1/2}$. The formula follows by matching Taylor coefficients, since $0<r\le1$. The weighted log sum is therefore absolutely convergent and equals $[U'(0)(V_F,V_G)]_i$.

Now $(I-L)(zC)=-zC'(z)$, an exponentially decaying reward in $x=\ln z$ by the same weighted bound. The $k$th harmonic of its renewal limit for $k\ne0$ unfolds to
$$
\frac{\Gamma(1-\mathrm i k\omega)}{h}\,
 e^{\mathrm i k\omega c_i}
 \sum_j\pi_j e^{-\mathrm i k\omega c_j}\sum_r W_{jr}r^{\mathrm i k\omega}.
$$
This is obtained by integrating $rz e^{-rz}$ against $e^{-\mathrm i k\omega x}\,dx$ on the real line. A path from $j$ to $l$ has $r^{\mathrm i k\omega}=e^{\mathrm i k\omega(c_j-c_l)}$. The inner sum therefore keeps only the terminal phase after multiplication by $e^{-\mathrm i k\omega c_j}$. The remaining path weights give $wD_k^{-1}(V_F,V_G)$. Also $zC=(\partial_x^2+\partial_x)u$. After translating by integer periods, pass to the limit locally uniformly for $u-(x/h,0)$ and distributionally for the derivatives, with the affine term contributing only at frequency zero. Division by $\mathrm i k\omega(1+\mathrm i k\omega)$ gives (3).

For (2), the common renewal mean of $A_i-b_i$ and $T_i$ is $h^{-1}\int \pi (I-L)(u-J)\,dx$. For $R$ large, the integrals over $[-R,R]$ of $\pi(I-L)J$ are boundary terms $\langle\int_{R-a_{ij}}^{R}J_j-\int_{-R-a_{ij}}^{-R}J_j\rangle$. They equal
$$
\left(R+\langle a_{ij}b_j-a_{ij}-a_{ij}^2/(2h)\rangle,\
          -\langle a_{ij}P_{j*}\rangle\right).
$$
For marks, the remaining integral is $\int_0^\infty\pi(P-G'(z))\,dz/z^2=-\int_0^\infty\pi C_G(z)\,dz/z$. The boundary at zero vanishes because $\pi C_G(0)=0$. For depth,
$$
\lim_{Z\to\infty}\left[
\int_0^Z\left(1+\frac{1-\pi F'(z)}z\right)\frac{dz}z-\ln Z\right]
=\gamma-1+\pi U'(0)V_F.
$$
Indeed, integrate by parts between $\varepsilon$ and $Z$. Take $Z\to\infty$, using $F_i'=O(\ln(2+z))$. The lower boundary from $(1-\pi F')/z$ tends to $-1$, since $\pi C_F(0)=1$. For both components the remaining integrals of $C/z$ are computed with $\int_\varepsilon^\infty e^{-rz}\,dz/z=-\gamma-\ln(r\varepsilon)+O(\varepsilon)$ uniformly for $0<r\le1$. The subtractions use $wV_F=1$ and $wV_G=0$. This proves both formulas and their real analyticity.

### Claim 2. First harmonic and density

Write $\delta=|g(\omega)|$. The gamma reflection and recurrence formulas give
$$
|g(u)|^2=\frac{\pi}{u(1+u^2)\sinh(\pi u)} .
$$
For $\omega\ge1$, (3) thus bounds the sup norms of the centered profiles by $O(\delta)$ and their derivative norms by $O(\omega\delta)$. All their harmonics beyond $k=\pm 1$ together are $O(\delta e^{-\pi\omega/2})$. The constants are uniform on compact sets by the product bounds and $h>0$. These Fourier series equal the continuous profiles by uniqueness and absolute convergence.

The fixed point immediately gives $q-t=O(\delta)$. Write $T_i^{\circ}=T_i-t$. Since all $q_i,t_i$ are bounded away from zero on compact sets,
$$
q(x)-t=\sum_i t_i T_i^{\circ}(x+\ln t_i)+O(\omega\delta^2).
$$
This replaces the weights at cost $O(\delta^2)$ and the arguments at cost $O(\omega\delta^2)$. Expand $\sum_i q_i(\ln q_i+hb_i)$ at $t$. The derivative is $\ln t_i+1+hb_i$, and the constant $1$ cancels by zero total mass of $q-t$. The same weight and argument replacements in the centered part of $hA$ cost $O(\omega\delta^2)$. Equation (3) now gives the coefficient $g(\omega)Q_1E_1$, with the two linearized contributions combined in $V$. Since $\omega\delta=O(e^{-\pi\omega/2})$, the error has the stated size. For example the range of $B$ has diameter
$$
4|g(\omega)Q_1E_1|+O\bigl(|g(\omega)|e^{-\pi\omega/2}\bigr).
$$
Multiplication by $h/(\ln2)^2$ gives the diameter of the cluster interval in (1). The scale $|g(\omega)|$ is asymptotic to $d^{3/2}e^{-\pi^2/d}/(2\pi)$ as $d\downarrow0$.

In the binary case $|Q_1|\ge |t_0-t_1|$ and $|E_1|\ge\bigl||w_0V_0|-|w_1V_1|\bigr|$ for any phases. Both bounds are locally uniformly positive under the strict inequalities in the claim. Their failure sets are zeros of real-analytic functions $(t_0-t_1)$ and $(w_0V_0)^2-(w_1V_1)^2$ on the connected positive binary domain. A biased independent source shows that neither is identically zero. In that case $t=\pi$, $b=0$, $V_G=0$ and $w_i(V_F)_i=\pi_i$, since all $M_\ell$ have common rows and $wV_F=1$. This proves the open dense assertion.

Nonlattice sources are dense and of full Lebesgue measure, since even the ratio of the two self-loop costs is irrational off a countable union of null curves. They have a limit by (1) and (2). For density of oscillation, take a nonlattice $P$ from the open dense set just identified. Round each $a_{ij}/\eta$ to a positive integer $k_{ij}$ for small $\eta>0$. Choose $\delta_\eta>0$ so that the Perron root of $(e^{-\delta_\eta k_{ij}})$ is one, and normalize by its positive right eigenvector $r$ to give transition probabilities $e^{-\delta_\eta k_{ij}}r_j/r_i$. The root exists uniquely by strict monotonicity of the Perron root. For any fixed $\lambda>0$ the matrix at $\delta=\lambda\eta$ tends to $(p_{ij}^\lambda)$, whose Perron root is less than one for $\lambda>1$ and greater than one for $\lambda<1$ by the strict row-sum bounds. Hence $\delta_\eta/\eta\to1$ and the normalized stochastic matrices tend to $P$. They are lattice, since the eigenvector factors telescope around cycles. Their maximal spans tend to zero. If a subsequence had spans bounded below, the integer multiples of the span along each simple cycle could be kept fixed on a further subsequence because the finitely many simple cycle costs stay bounded. The spans then converge to a positive span for $P$, a contradiction. Equation (4) shows that the approximating matrices eventually oscillate.

### Claim 3. Varying proportions and the initial-state comparison

When $q$ is constant, averaging its fixed point in $x$ forces $q=t$. Conversely $q\equiv t$ if $t$ solves its fixed point at every phase. Inserting (3), this holds precisely when
$$
Q_k\,wD_k^{-1}V_G=0\qquad(k\ne0).
$$
Identical rows give $V_G=0$ and equal phases give $wD_k^{-1}V_G=0$. For unequal rows in the binary case, $(P-I)P$ has rank one, as its eigenvalue on the nonconstant eigenspace is $\lambda(\lambda-1)$, with $\lambda=p_{00}-p_{10}\ne0$. Thus $V_G\ne0$. Because $w$ is strictly positive and $wV_G=0$, the two weighted rows of $V_G$ are nonzero and opposite. Consequently $wD_k^{-1}V_G=0$ exactly when the phases coincide at frequency $k$. If they differ at frequency one, $Q_1$ can vanish only for equal $t_i$ and an antipodal phase pair. That pair forces $Q_k=0$ for all odd $k$ and $wD_k^{-1}V_G=0$ for all even $k$.

In each constant-$q$ lattice case, the actual coefficient of $B$ is $g(k\omega)Q_k wD_k^{-1}V_F$. Simultaneous approximation supplies integers $k\to\infty$ with all phases of $k\omega c_i$ and $k\omega\ln t_i$ tending to zero modulo $2\pi$. Then $Q_k\to1$ and $wD_k^{-1}V_F\to1$, so $B$ oscillates in all these cases, as also obtained by the previous attempt.

For the displayed family, the root exists uniquely by strict decrease of the left side and increase of the right side. Write $v=v_K$, $u=v^{1/K}$ and $v_\infty=(\sqrt5-1)/2$. Evaluating the defining equation at $v_\infty$ shows $v>v_\infty$ since $(1-v_\infty)(1-v_\infty^2)=v_\infty^3$. The three simple cycle products are $u^K$, $u^{2K+1}$ and $u^{3K}$, so $d_K=-\ln u$ by $\gcd(K,2K+1)=1$. Moreover
$$
u^{2K+1}<1-v<u^{2K}.
$$
The upper bound follows from $v>v_\infty$. The lower bound follows from $1-v-v^{2+1/K}=(1-v)(1-v^{2+1/K})-v^{3+1/K}>0$. The cross-edge exponent in base $u$ therefore lies strictly between consecutive integers and the phases are distinct. Also $p_{10}>p_{00}>1/2$ by the same inequalities, so $P_K$ is dependent and both stack mark means have $t_0>1/2$ (every next-mark probability of zero is at least $p_{00}$). The criterion for constant $q$ fails for every $K$. By the defining equation, $v_K\to v_\infty$, so $d_K\to0$ and $P_K$ tends to the biased independent source with $\pi_0=v_\infty$. The local lower bound in Claim 2 applies for all sufficiently large $K$.

For the initial-state comparison in [1, Thm. 2], use the first column of $T_i$. Its two starting-state profiles have difference with nonzero first harmonic, since both $e^{\mathrm i\omega c_0}-e^{\mathrm i\omega c_1}$ and the first entry of $wD_1^{-1}V_G$ are nonzero. The fixed-key de-Poissonization above gives $\mathbb E[T^c_m]/m=T_{c,0}(\ln m)+o(1)$ for their mark count $T^c_m$. The mark convention agrees with [1, Eq. (6)]. The phases $\ln m\bmod d$ traverse the whole period asymptotically, so the difference of the normalized expectations does not tend to zero. Theorem 2 states the comparison for both starting states without an arithmetic restriction. Appendix A.13 already allows an initial-state subscript on the periodic term. This example shows that the subscript affects the leading term.

## Verification

I checked the stack recurrence and the fixed-count conversion against the December 12 attempt. As a check of signs and normalization, for the fair binary independent source the formula gives $B_0=\gamma-1+(\ln2)/2-(\ln2)\sum_{j\ge1}(2^j-1)^{-1}$, the constant part of the fair digital search tree path length after removing $m\log_2 m$ and converting the coefficient to nats. Here $t=(1/2,1/2)$ and the product derivative in (2) is $(\ln(1/2))\sum_{j\ge1}(2^j-1)^{-1}$.

As a finite check on the signed expansion's initial condition and matrix order, the code below compares Poisson derivatives from the fixed-count binomial recursion with derivatives from the differential equation. It uses exact fractions for the 36 binary matrices with first-column entries in $\{1/7,\ldots,6/7\}$ and derivative orders zero through ten of $C$. It checks the depth and the first mark coordinate. The other mark coordinate follows from the total mark count.

```python
from fractions import Fraction as F
from itertools import product
from math import comb

checks = 0
for a, b in product(range(1, 7), repeat=2):
    P = [(F(a, 7), F(7-a, 7)), (F(b, 7), F(7-b, 7))]
    for use_depth in (True, False):
        means = [[F(0)], [F(0)]]
        for n in range(1, 13):
            for i, (p, q) in enumerate(P):
                extra = n if use_depth else p
                means[i].append(extra + sum(
                    comb(n-1, j) * p**j * q**(n-1-j)
                    * (means[0][j] + means[1][n-1-j]) for j in range(n)
                ))
        v = [F(1), F(1)] if use_depth else [
            sum(P[i][j] * P[j][0] for j in range(2)) - P[i][0]
            for i in range(2)
        ]
        for k in range(11):
            order = k + 2
            for i in range(2):
                direct = sum((-1)**(order-j) * comb(order, j) * means[i][j]
                             for j in range(order+1))
                assert (-1)**k * direct == v[i]
                checks += 1
            v = [v[i] - sum(P[i][j]**order * v[j] for j in range(2))
                 for i in range(2)]
assert checks == 1584
```

The asymptotic and counterexample arguments use analytic proofs. The catalog entry records `lean_status: pending`, so Lean verification awaits a frozen statement. Independent review remains pending.

## Dead Ends

The unrestricted question is whether a lattice source with varying $q$ can have constant $B$. The unperturbed length harmonic does not answer it, since changing the stack weights contributes at the same first order. Formula (4) includes that contribution, but can lose its lower bound near either a balanced mean row or balanced effective depth weights. The all-harmonic simultaneous-approximation argument for constant $q$ does not control the new frequency mixing from the arguments $x+\ln q_i(x)$. Thus the small-span result leaves exceptional binary regimes and the general finite-alphabet noncancellation question open.

## References

- Prior attempt [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md), Claims 1–2 and its signed path expansion. The exact perturbation bound here uses the terminal-state simplification and the zero-frequency formulas.
- [1] P. Jacquet and W. Szpankowski, [Analysis of Lempel-Ziv'78 for Markov Sources](https://doi.org/10.4230/LIPIcs.AofA.2020.15), published AofA 2020 version, Eq. (6), Theorems 2–3 and 5, Corollary 7, and Appendix A. They compute the binary mark mean by a Mellin product and discuss small periodic terms. The counterexample concerns Theorem 2's starting-state comparison. The redundancy in (1) uses the problem's factorial length.
- [2] S. Janson, [Renewal theory in the analysis of tries and strings](https://www2.math.uu.se/~svantejs/papers/sj242.pdf), Theor. Comput. Sci. 416, 2012, Appendix A. See also G. Alsmeyer, [Quasistochastic matrices and Markov renewal theory](https://doi.org/10.1239/jap/1417528486), J. Appl. Probab. 51A, 2014, Theorem 1.3 for nonarithmetic Markov renewal.
- G. Louchard and W. Szpankowski, [On the average redundancy rate of the Lempel–Ziv code](https://doi.org/10.1109/18.567640), IEEE Trans. Inf. Theory 43(1), 1997, published paper, memoryless asymptotics and the discussion of the Markov case.
- I searched for later work using combinations of “Lempel–Ziv 78 Markov redundancy”, “lattice oscillation”, “non-binary”, and “Jacquet Szpankowski erratum”. The located primary LZ78 results provide the binary stack analysis and periodic profile. I found no later proof of the stated initial-state comparison in the shifted lattice, the noncancellation result for varying $q$, or the binary density result. Equation (2) is a renewal re-expression of the mark mean in the binary case.
