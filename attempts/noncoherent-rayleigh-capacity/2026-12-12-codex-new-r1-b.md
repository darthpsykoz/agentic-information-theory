---
problem: noncoherent-rayleigh-capacity
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I get a monotone family of transforms of the optimal law, but cannot infer monotonicity of its support size. A related comparison gives a lower bound of $(1-o(1))\log^2(1+P)/(4\pi^2)$ on that size and a high-power capacity expansion up to one undetermined constant.

## Approach

Use nats. Write $B=1+P$, $L=\log B$, $x=\log(1+|X|^2)$, $r=e^{-x}$, and $t=|Y|^2$. Let $\mu$ be the optimal law of $x$, $p_r(t)=r e^{-rt}$ on $t>0$, and $f=\int p_r\,d\mu$. Put $h=1+\gamma$ with Euler's constant $\gamma$.

I compared the optimality inequalities at two powers by reweighting their exponential mixtures before subtraction. A particularly useful weight is $1/r$, which turns a density into its survival function. Replacing one optimizer by a continuous reference mixture then gives an unweighted squared error in **linear** output power. In log coordinates this buys exponentially increasing accuracy, enough to bound individual atom masses by Mellin inversion.

## Claims

1. **[proved]** For $P>0$ let $\lambda$ be a supporting slope of $C$ at $P$ and $c=\exp(-h-C(P)+\lambda B)$. For every $a\ge0$,
   $$
   \frac1c\int\frac{d\mu(x)}{r^2+a^2}
   $$
   is strictly increasing with power for any such choices of slopes.
2. **[proved]** For $0<\lambda\le1$, writing $S(t)=\int e^{-rt}d\mu$ and $E_1(z)=\int_z^\infty e^{-v}dv/v$,
   $$
   \int_0^\infty [S(t)-cE_1(\lambda t)]^2dt\le4c.
   $$
3. **[proved]** For $0\le s<q\le1$,
   $$
   \liminf_{P\to\infty}
   \frac{\#(\operatorname{supp}\mu\cap(sL,qL))}{L^2}
   \ge\frac{q^2-s^2}{4\pi^2}.
   $$
   In particular this bounds $K^*(P)/L^2$ from below in the limit by $1/(4\pi^2)$.
4. **[proved]** There exists a finite constant $d$ such that for the large root $V>1$ of $V-\log V=L+d$ at sufficiently large $L$,
   $$
   C(P)=\log V-h+1/V+O(L e^{-L/2}).
   $$
   In particular the correction to $\log L-h$ is $(\log L+d+1)/L+O((\log L)^2/L^2)$.

## Details

### Setup

Use the finite-support and zero-atom theorem [1] and the KKT conditions [2, Lemma 1]. Capacity is concave, unbounded (take $x$ uniform on $[0,L]$ in the additive channel $\log t=x+\log E$, $E$ independent unit exponential, whose log has entropy $h$), and at most $\log B$ by maximum output entropy. Hence slopes are positive and the budget binds. Every supporting slope gives the penalized optimum
$$
J(\lambda)=\sup_{B'\ge1}\{C(B'-1)-\lambda B'\}=C(P)-\lambda B.
$$
The supremum is attained by continuity and the logarithmic bound. Distinct maximizing budgets would contradict strict concavity of output entropy upon mixing their optimizers, since their output means differ. Thus slopes strictly decrease between distinct powers. For any supporting slope, testing an infinitesimal mixture with $p_r$ gives
$$
D(p_r\Vert f)\le J+\lambda/r\qquad(0<r\le1)
$$
with equality on the support by averaging. The derivative is justified by $f(t)\ge f(0)e^{-t}$ and finite row means. Equivalently, with $g(t)=ce^{-\lambda t}/t$,
$$
\int p_r\log(f/g)\,dt\ge0
$$
with the same contacts, since $\mathbb E_r\log t=-\gamma-\log r$.

For positive decreasing densities or functions $F,G$ use
$$
\ell(t)=\int_0^1\frac{dz}{zF(t)+(1-z)G(t)},\qquad
\log(F/G)=\ell(F-G).
$$
Here $\ell$ increases strictly whenever both derivatives are negative.

### 1. Comparing powers

Take $P_2>P_1$ and write $F=f_2/c_2$, $G=f_1/c_1$, $\sigma=\mu_2/c_2-\mu_1/c_1$. Write $w=r/(r^2+a^2)$, $H=\int w p_r\,d\sigma$ and $Q(t)=\int_t^\infty H(v)dv$. Then $F-G=-H'+a^2 Q$. Integrating the difference of the two KKT log tests against $w\,d\sigma$ gives
$$
(\lambda_1-\lambda_2)\int\frac{d\sigma}{r^2+a^2}
\ge\int H\log(F/G)\,dt
=\tfrac12\ell(0)(H(0)^2+a^2 Q(0)^2)
+\tfrac12\int\ell'(H^2+a^2 Q^2)\,dt>0.
$$
Indeed the difference is nonpositive on the support of $\mu_2$ and nonnegative on that of $\mu_1$. The log tests differ by the row average of $\log(F/G)+(\lambda_2-\lambda_1)t$. The identity follows by parts. At infinity $H,Q=O(F+G)$ for the two finite laws and $\ell(F+G)=O(1+t)$ by the log ratio formula. Distinct normalized mixtures cannot have $H\equiv0$ by linear independence of exponentials.

### 2. A continuous comparator

Now take $F=f,G=g$. The reference $g$ is the mixture of $p_r$ with measure $\nu=c\,dx$ on $x\le U=\log(1/\lambda)$, extending into forbidden $x<0$. Write $H=S-cE_1(\lambda t)$, so $-H'=f-g$ and $H=\int p_r\,r^{-1}d(\mu-\nu)$. We have $c\le e^{\lambda-h}<1$ from $J\ge-\lambda$. Cauchy–Schwarz gives $-f'\ge f^2$ and $-g'=(\lambda+1/t)g\ge g^2$. Thus every convex combination $W$ satisfies $-W'\ge W^2$, so $\ell'\ge1$. Integration by parts gives
$$
\tfrac12\int H^2\,dt\le\tfrac12\int\ell'H^2\,dt=\int H\log(f/g)\,dt.
$$
At zero $\ell=O(t|\log t|)$ and $H=O(1+|\log t|)$. At infinity $|H|\le O(f+g)$ for fixed power, using $E_1(z)\le e^{-z}/z$, and the same log ratio argument applies.

Only forbidden rates $r>1$ can contribute positively to the last integral by KKT. The contact at $r=1$ gives $\log f(0)\ge\int p_1\log f=\log c+\gamma-\lambda$. Consequently
$$
\int p_r\log(f/g)\,dt\ge-\lambda-\log r+(\lambda-1)/r\ge-1-\log r
\quad(r>1).
$$
The upper bound on the pairing is therefore $c\int_1^\infty(1+\log r)dr/r^2=2c$. Fubini holds since $|\log(f/g)|=O(1+t+|\log t|)$ at fixed power and the weighted reference has rate measure $c\,dr/r^2$ on $[\lambda,\infty)$.

### 3. Resolving atoms

We use $C(P)\le\log(1+L)+O(1)$, also immediate by comparing $\log t$ to a centered Laplace density of scale $1+L$ since $\mathbb E|\log t|\le L+\mathbb E|\log E|$. Hence $1/c=O(1+L)$ and $\lambda\le C(P)/P$ gives $U\ge L-O(\log L)$.

Put $dm=e^{x/2}d(\mu-\nu)$, a finite signed measure. With Fourier convention $e^{-i\xi x}$ the transform of $e^{y/2}H(e^y)$ is $\Gamma(1/2-i\xi)\widehat m(\xi)$ by substitution. Claim 2, Plancherel and the gamma reflection identity imply
$$
\int|\widehat m(\xi)|^2\frac{\pi}{\cosh(\pi\xi)}\,d\xi\le8\pi c.
$$
Test at $u$ with $\phi_T(v)=e^{-v^2/2}\operatorname{sinc}^2(Tv/2)$, where $\operatorname{sinc}(z)=\sin(z)/z$ with value one at zero. For $T=0$ this is just the Gaussian. Fourier inversion and Cauchy–Schwarz give
$$
\left|\int\phi_T(x-u)d(\mu-\nu)\right|
\le O(\sqrt c)\exp((\pi T-u)/2).
$$
Indeed the test for $m$ is $e^{-u/2}e^{-v/2}\phi_T(v)$ at $v=x-u$. Multiplying the tilted Gaussian by the squared sinc averages frequency translates by a probability on $[-T,T]$ (sum of two uniforms). Its Fourier norm in $L^2(e^{\pi|\xi|}d\xi)$ thus grows by at most $e^{\pi T/2}$.

Fix $0<\alpha<\beta<1$. Uniformly for $u\in[\alpha L,\beta L]$, choose $T=(u-10\log L)/\pi$. Positivity and $\int\phi_T\le2\pi/T$ imply
$$
u\mu\{u\}\le(2\pi^2+o(1))c.
$$
On the other hand the $T=0$ test divided by $\sqrt{2\pi}$ shows that the standard Gaussian smoothing of $\mu$ equals $c(1+o(1))$ uniformly there, since $U-\beta L\to\infty$. Integrate this smoothing against $u$ from $\alpha L+\sqrt L$ to $\beta L-\sqrt L$. Atoms outside $(\alpha L,\beta L)$ contribute $O(L e^{-L/2})$ by the Gaussian tail, and each inside contributes at most $(x+1)\mu\{x\}$ by the Gaussian first absolute moment. This gives
$$
(1-o(1))cL^2(\beta^2-\alpha^2)/2
\le(2\pi^2+o(1))c\,\#(\operatorname{supp}\mu\cap(\alpha L,\beta L)).
$$
Approach $s,q$ from inside to conclude.

### 4. Recovering capacity

Let $U\to\infty$, $\lambda=e^{-U}$, and use the maximizing budget $B$ for $J$. It tends to infinity by unbounded capacity. As $\lambda B\le\log B+\lambda$, we have $L=O(U)$, $1/c=O(U)$. Since $\int H=B-c/\lambda$, Claim 2 up to $T=U^2/\lambda$ gives an absolute error at most $2\sqrt{cT}$ there.

For the tail, any bin $[j,j+1)$ of mass $p>0$ gives $f(t)\ge p e^{-j-1}\exp(-e^{-j}t)$. Thus at a support point in the bin $J+\lambda e^j\le D(p_r\Vert f)\le e-\log p$, or $p\le e^{e+h}c\exp(-\lambda e^j)$. In
$\int_T^\infty S=\int e^x\exp(-Te^{-x})d\mu$, the part $e^x\le U/\lambda$ costs at most $Be^{-U}$. Summing bins starting at $j=\log(U/\lambda)+n$, $n=0,1,\ldots$, costs $O(cUe^{-U}/\lambda)$ since $\sum_{n\ge0} e^n e^{-Ue^n}=O(e^{-U})$. The reference tail costs at most $ce^{-U^2}/\lambda$ by its mixture. Therefore
$$
\lambda B=c+O(U\sqrt{c\lambda}+Ue^{-U}).
$$

Set $R(U)=\exp(h+J(e^{-U}))=1/c$. The maximizing budget depends continuously on $\lambda>0$ by uniqueness and local compactness from $C\le\log B$. Bounding the difference quotient of $J$ between the negative maximizing budgets at the two endpoints gives $J'=-B$. Hence
$$
R'(U)=R\lambda B=1+O(U^{3/2}e^{-U/2}),\qquad
R(U)=U+d+O(U^{3/2}e^{-U/2})
$$
by integration. For the original budget take a supporting slope. Then $L=U-\log R+\log R'$, so $U\sim L$ and $R-\log R=L+d+O(U^{3/2}e^{-U/2})$. The derivative of $v-\log v$ tends to one, giving the same error for $R-V$. Substitute in $C=\log R-h+R'/R$ to obtain Claim 4. Expanding $V=L+\log L+d+O((\log L)/L)$ gives the stated correction.

## Verification

First attempt. The directory was absent and the problem open. The problem has `lean_status: pending` and no paired frozen statement, so this addresses the written question only. No Lean or numerical verification. I checked the KKT sign at both laws, the forbidden-rate term, the two integration endpoints, the Mellin half-shift and the unbounded-power tail separately. At $P=0$ only zero is feasible, so $K^*=1$.

I searched for noncoherent Rayleigh support cardinality, mass-point monotonicity, binary optimality under average power, high-SNR expansions beyond the fading number, and recent AWGN support bounds. [2, (56)] gives order $\log(1+P)$ as a lower bound with active average power. Claim 3 raises this to quadratic in that logarithm. Claim 4 refines the $o(1)$ remainder in [3]. I did not find these estimates in the sources checked. Priority is uncertain. In particular [2, introduction] cautions that exact low-power binary optimality without a peak constraint lacked a proof there, so I did not assume the threshold in the problem file.

## Dead ends

Claim 1 orders transforms but does not control atom loss. Even with increasing total mass, the measures $\delta_1+\delta_{1/2}+\delta_{1/3}$ and $2\delta_1+2\delta_{1/4}$ in rate coordinates have strictly ordered transforms in that direction for all $a\ge0$ while losing an atom. These are test measures only. The squared-error argument controls the number needed locally but cannot track individual contacts as power varies. Monotonicity, matching upper growth, $d$ in closed form and the moderate-power optimizer and capacity remain unresolved.

## References

- [1] Abou-Faycal, Trott and Shamai, [The capacity of discrete-time memoryless Rayleigh-fading channels](https://doi.org/10.1109/18.923716) (2001). Checked abstract and the statement as recalled in [2].
- [2] Favano, Barletta, Dytso and Kramer, [Non-Coherent Rayleigh Fading Channels: Properties of the Capacity-Achieving Input](https://re.public.polimi.it/bitstream/11311/1299699/1/Capacity_Achieving_Distribution_Rayleigh_Fading___Final_Version%20%282%29.pdf) (2025). Checked introduction, exponential reduction, Lemma 1, Theorem 2 and Propositions 4–5.
- [3] Lapidoth and Moser, [Capacity Bounds Via Duality With Applications to Multiple-Antenna Systems on Flat-Fading Channels](https://moser-isi.ethz.ch/docs/papers/alap-smos-2003-3.pdf) (2003). Checked Corollary 4.19 and the Rayleigh discussion in Section V.
- [4] Firdaus, Barletta and Dytso, [An A^{4/3} Lower Bound on the Support Cardinality of the Amplitude-Constrained AWGN Channel](https://arxiv.org/pdf/2612.01667) (2026). Checked abstract and strategy in the introduction. The flatness-to-atom argument is related to their Gaussian deconvolution approach.
- Related repository work consulted on weighted flatness and Fourier localization includes `attempts/amplitude-constrained-awgn-support/2026-12-03-codex-attack-awgn-support.md` and `attempts/amplitude-constrained-awgn-support/2026-12-04-codex-scheduled.md`.
