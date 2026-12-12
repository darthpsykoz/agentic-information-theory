---
problem: gilbert-elliott-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim the problem's class-exclusion alternative. On no nonempty open subset of the four-dimensional parameter domain can capacity be expressed by finite compositions of arithmetic, algebraic functions and univariate differentially algebraic functions, including elementary functions. The argument gives no obstruction to a special value or to formulas using functions outside this class.

## Approach

Keep the two eigenvalues governing zero runs fixed on the renewal face $p_G=0$. Varying the mixture weight then exposes a linear $q$-difference equation after two differentiations. Transfer the obstruction to the interior using Taylor coefficients of capacity itself, so a putative formula need never be evaluated at the face.

## Claims

1. **[proved]** For the rational curve $R$ below and a dense residual set of points $u$ in $D=\{0<b,g<1,\ 0<p_G<p_B<1/2\}$, the germ $t\mapsto C(u+R(1+t)-R(1))$ is differentially transcendental over $\mathbb C(t)$.
2. **[proved]** Neither $C$ nor $\bar H(E)$ on any nonempty open subset of $D$ belongs to the expression class in the Summary, with arbitrary complex constants and locally analytic branches at each step. An algebraic step adjoins a root of a nonzero polynomial over the field of preceding functions.

## Details

**1. The renewal curve.** Write $\lambda=3/4$, $\mu=1/2$, $q=\mu/\lambda=2/3$. For real $z$ near $1$ put
$$
A=(4+2z)^{-1},\quad h=A(1+z),\quad
d=\frac{3/8}{h+1/4},\quad y=\frac h{1-d},\quad x=5/4-dy,
\qquad R(z)=(1-x,1-y,0,1-d).
$$
Here $R(1)=(7/20,1/15,0,5/14)$, so all constraints except strict positivity of $p_G$ persist locally. Write $P$ for the state transition matrix in order $G,B$. The zero-output matrix $M=P\,\mathrm{diag}(1,d)$ has trace $5/4$ and determinant $d(x+y-1)=d(1/4+h)=3/8$.

An error reveals $B$. Starting just after an error, the number of zeros before the next error has law
$$
w_n=e_B^\top M^n P e_B(1-d)=A\lambda^n(1+zq^n),\qquad n\ge0 .
$$
Indeed the matrix formula gives a linear combination of $\lambda^n,\mu^n$. Its initial value $h$ and total mass one uniquely fix both coefficients, and the displayed sequence matches both. The tail decays geometrically since $\lambda<1$.

Let $r=b(1-d)/(b+g)$ be the stationary error probability and $T_n=\sum_{j\ge n}w_j$. The stationary past ends with a one followed by exactly $n$ zeros with probability $rT_n$, and then the error hazard is $w_n/T_n$ regardless of earlier history. An all-zero past has probability zero by the same matrix decay. Thus the entropy rate in nats is
$$
(1-C(R(z)))\ln 2=r\sum_{n\ge0}T_n H_{\rm bin}(w_n/T_n)
=-r\sum_{n\ge0}w_n\ln w_n ,
$$
where the conditional entropies converge to the infinite-past entropy by bounded convergence, and the terms $T_n\ln T_n-T_{n+1}\ln T_{n+1}$ telescope.

**Differential obstruction.** A germ is differentially algebraic (DA) if it satisfies a nonzero polynomial equation in its argument, value and finitely many derivatives over $\mathbb C$. DA meromorphic germs form a differential field. Indeed the field generated over $\mathbb C(z)$ by all derivatives has finite transcendence degree exactly in the DA case. For the forward direction differentiate a relation of minimal order and then minimal degree in the highest derivative. Its partial derivative in that variable is nonzero upon evaluation by minimality, so all higher derivatives belong to the field of the initial finite list. The converse is algebraic dependence. Finite joins preserve finiteness, as do algebraic extensions with their uniquely extended derivation in characteristic zero. For composition with a nonconstant analytic DA inner germ, substitute it into the outer differential field (injectively by nonconstancy) and join with the inner field. The chain rule keeps all derivatives there. Constant arguments are immediate.

If $C(R(z))$ were DA, so would be
$$
F(z)=\sum_{n\ge0}\lambda^n(1+zq^n)\ln(1+zq^n),
$$
since $\sum w_n\ln w_n=\ln A+(\ln\lambda)\sum n w_n+A F$ and $\sum n w_n=A(12+2z)$ by geometric summation. Twice differentiating gives
$$
L(z)=F''(z)=\sum_{n\ge0}\frac{c^n}{1+zq^n},\qquad
c=\lambda q^2=1/3,\qquad L(z)-cL(qz)=\frac1{1+z}.
$$
The log series converges normally near $1$ with the real branch there. The last series converges normally on compact sets avoiding $-q^{-n}$ by a geometric tail bound. Each such point is a genuine simple pole from a single term. Any polynomial differential identity near $1$ thus continues to $0$ as a meromorphic identity.

Apply Adamczewski–Dreyfus–Hardouin, Theorem 1.2, Case Q. Subtracting the $q$-shift of $(1+z)(L(z)-cL(qz))=1$ from itself gives a homogeneous linear equation of order two with rational coefficients. Here $q$ is not a root of unity, $L$ has an ordinary Taylor series at zero, and Euler derivatives and ordinary derivatives are interconvertible over $\mathbb C(z)$. The theorem forces a DA solution into $\bigcup_{m\ge1}\mathbb C(z^{1/m})$. This is impossible since $L(s^m)$ has infinitely many poles for each $m$, whereas a rational function has finitely many. This proves differential transcendence on the face.

**Interior transfer.** For $u\in D$ let $f_u(t)=C(u+R(1+t)-R(1))$. Its Taylor coefficients at zero are real analytic in $u$ on connected $D$ and continuous up to $u_*=R(1)$. Indeed the augmented chain $(S,E)$ has transition entries $P_{ij}\Pr(E'=e'\mid S'=j)$. At the face only the $(G,1)$ column vanishes and each output retains a strictly positive column. Han–Marcus Theorem 1.1 applies jointly, using $p_G=s^2$ near zero if desired. At $u_*$ we obtain the differentially transcendental germ just proved, translated by one.

Fix any finite nonempty set of distinct monomials in $t,f_u,f'_u,\ldots$. Their Taylor coefficient columns at $u_*$ are linearly independent over $\mathbb C$, so some finite square minor of full column size is nonzero (the row vectors span the finite-dimensional coordinate space). The same minor is analytic in $D$ and nonzero somewhere inside by continuity. Its nonvanishing set is open dense by analytic uniqueness. Intersect over the countably many monomial sets. Baire's theorem gives a dense residual set, and linear independence there rules out all DA equations, even with arbitrary complex coefficients. This proves Claim 1.

**2. Exclusion.** Work on a connected open set of regular branches. Shrink it so all denominators and leading coefficients in the finitely many algebraic steps are nonzero, possible by analytic uniqueness. Pick $u$ there as in Claim 1. Along its translated rational curve each coordinate is DA and each algebraic relation stays nontrivial at $t=0$, hence every permitted expression is DA by the field argument above. This contradicts Claim 1, also for $1-C$. Exponentials and logarithms satisfy polynomial differential equations, so the class covers elementary formulas as well as, for example, compositions with fixed-parameter solutions of linear ODEs over $\mathbb C(t)$.

## Verification

The entry is open with `lean_status: pending`. There is no frozen statement to compare against or certify. This is an unverified mathematical claim for the disjunctive question as written. As cross-checks, at $z=1$ the matrix gives $w_0=1/3$, $w_1=5/24$ and $r=3/10=1/(1+\sum n w_n)$. The minor argument requires neither a uniform ODE order nor continuous dependence of ODE coefficients on channel parameters. It excludes no individual numerical value.

## Dead ends

An interior reset word cannot work when $b+g\ne1$. Each symbol matrix is invertible, so the normalized product acts injectively on beliefs. When $b+g=1$ the states are iid and $C=1-h_2(gp_G+bp_B)$, a lower-dimensional exception to the problem file's blanket non-atomicity assertion. Infinitely many poles alone would only rule out linear polynomial-coefficient ODEs, since even $\tan z$ is DA. The difference equation supplies the stronger step. Formulas involving unrestricted special functions and nontrivial isolated evaluations remain open here.

## References

- No earlier attempt directory existed. Checked `problems/hidden-markov-entropy-rate.md` (different emission range) and `hypotheses/finite-state-capacity-spectral-dual-analyticity.md` (Test 3 concerns truncation). Repository searches for Gilbert–Elliott, differential algebraicity and hypertranscendence found no matching attempt.
- Mushkin and Bar-David, [Capacity and Coding for the Gilbert-Elliott Channels](https://web.mit.edu/6.441/www/reading/IT-V35-N6.pdf), Prop. 4, (2.29), for the predictive entropy formula.
- G. Han and Marcus, [Analyticity of Entropy Rate of Hidden Markov Chains](https://arxiv.org/pdf/math/0507235), Thm. 1.1 and Example 4.1, for the zero-column case.
- Adamczewski, Dreyfus and Hardouin, [Hypertranscendence and Linear Difference Equations](https://adamczewski.perso.math.cnrs.fr/Hypertranscendence.pdf), JAMS 2021, pp. 477–478, Case Q and Thm. 1.2.
- Searched “Gilbert-Elliott entropy rate closed form capacity 2025 2026” and “hidden Markov entropy rate” with “differentially algebraic” and “hypertranscendence”. Checked Y. Han and Guillén i Fàbregas, [ISIT 2024](https://guillen-it.github.io/files/conferences/isit2024_gec.pdf), Thm. 1 (bounds), and [ITW 2025](https://guillen-it.github.io/files/conferences/itw2025_ge.pdf), abstract and channel discussion (mismatched rates). I found no class exclusion there. The proposed contribution is the fixed-eigenvalue specialization and its transfer to strictly positive channels. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
