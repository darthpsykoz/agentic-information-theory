---
problem: noncoherent-rayleigh-capacity
date: 2026-12-12
attempter: codex-scheduled
model: GPT-6 (Codex)
type: full-solution-claim
status: unverified
---

## Summary

I claim that the optimal number of amplitudes is nondecreasing under the average power constraint alone. Each transition adds one amplitude, which arrives from infinity with vanishing probability. A separate interval certificate puts the first transition at $0.4578432399<P_2<0.4578432400$ in linear power units.

This is a proof claim for the stated monotonicity target. The formulas for capacity and locations below are implicit. A general moderate-power closed form and the precise high-power growth of the support size remain open.

## Approach

I use the exponential model and normalization of [the previous attempt](2026-12-12-codex-new-r1-b.md). A finite stationary constellation passes the full optimality test precisely when its slowest exponential rate is at most the power multiplier. Counting zeros gives this test and rules out changes at any finite amplitude. The key remaining issue is the direction in which the slowest rate crosses the multiplier. Differentiate the contact equations **after adding a common dilation**. This makes all contacts move in one direction while at least one exponential moves the other way relative to the multiplier. The signs this forces on a Laplace transform determine the direction at the slowest rate.

## Claims

1. **[proved]** The finite equations and one scalar inequality in (1) below characterize the optimum at every positive power. Every interior contact is exactly double and the endpoint contact is simple. Exactly one support rate is at or below the multiplier.
2. **[proved]** At equality in the scalar test, the smooth continuation of the stationary law with the same number $m$ of points satisfies $dr_m/d\lambda<1$ for the smallest rate $r_m$.
3. **[proved]** $K^*(P)$ is nondecreasing. At each change at positive power $P_m$, its value is $m$ on the left and at $P_m$, and $m+1$ just to the right. Changes are locally finite on $(0,\infty)$.
4. **[proved]** At any such transition, if $\delta$ is the excess of the continued slowest rate over the multiplier on the right, the new rate $s$ and its probability $p$ satisfy
   $$
   s\sim\frac{\delta}{\log(1/\delta)},\qquad
   \log(1/p)\sim\frac{C'(P_m)}{\delta}\log^2(1/\delta).
   $$
5. **[proved]** With the finite interval computation below, $K^*(P)=2$ exactly for $0<P\le P_2$, where $0.4578432399<P_2<0.4578432400$. Every integer $m\ge2$ occurs and has exactly one exit threshold $P_m$.

## Details

### 1. The contact test

Use nats, $B=1+P$, rate $r=1/(1+|X|^2)$ and output power $t=|Y|^2$. The row density is $p_r(t)=r e^{-rt}$ for $t>0$. Write $h=1+\gamma$ with Euler's constant $\gamma$. Use the finite support theorem with an atom at zero amplitude [1, 2]. For $P>0$ capacity is positive, so there are at least two rates.

Capacity is concave, finite by $C(P)\le\log B$ (maximum output entropy at fixed mean), and unbounded. Indeed $\log t=-\log r+\log E$ for independent unit exponential $E$, and taking $-\log r$ uniform on $[0,\log B]$ gives at least $\log\log B-h$ by conditioning the output on the noise. Thus every supporting slope $\lambda$ is positive and the budget binds. Concavity is strict since optimizers at different budgets have different output means and mixing gains strictly in output entropy.

Let $f$ be the optimal output and $J=C(P)-\lambda B$. Maximizing $I-\lambda\mathbb E[1/r]$ gives $D(p_r\Vert f)\le J+\lambda/r$ with equality on the support, by differentiation toward one row and averaging [2, Lemma 1]. The derivative also follows directly from $f(0)e^{-t}\le f(t)\le1$ and finite row means. Subtracting the equalities at two distinct rates determines the slope uniquely. Consequently $\lambda=C'(P)$ is continuous and strictly decreasing on $(0,\infty)$.

Put $M=\exp(h+J)$, $F=Mf$, and write
$$
 F(t)=\sum_{i=1}^m a_i e^{-r_i t},\qquad
 1=r_1>r_2>\cdots>r_m>0,\quad a_i>0.
$$
Define $U(t)=\log(tF(t))+\lambda t$ and $L(z)=\int_0^\infty e^{-zt}U(t)\,dt$ for $z>0$. Then $zL(z)=J+\lambda/z-D(p_z\Vert f)$ by $\mathbb E_z\log t=-\gamma-\log z$. The promised test is
$$
 L(r_i)=0\ (1\le i\le m),\qquad
 L'(r_i)=0\ (2\le i\le m),\qquad r_m\le\lambda .
 \tag{1}
$$
The equalities follow from optimality. The last condition is necessary since $zL(z)=(\lambda-r_m)/z-\log z+O(1)$ as $z\downarrow0$.

Conversely, for any such ordered positive mixture, recover
$$
 M=\sum_i a_i/r_i,\quad p_i=a_i/(Mr_i),\quad
 B=\sum_i p_i/r_i,\quad C=\log M-h+\lambda B .
$$
Here $p_i$ denotes an atom probability. The amplitude is $\sqrt{1/r_i-1}$. To justify the capacity formula it suffices to show $L\ge0$ on $(0,1]$. Then the row inequalities hold for $f=F/M$ and $J=\log M-h$, with equality on the proposed support. Averaging under any competitor and subtracting its output divergence to $f$ gives the converse, and averaging under the proposed law gives attainment.

We need two elementary zero counts, always counting multiplicity on the open positive axis.

- An exponential polynomial with distinct real exponents and polynomials of degrees at most $d_i$ has at most $\sum_i(d_i+1)-1$ zeros unless identically zero. Each application of $D+b$, where $D=d/dt$, loses at most one zero by Rolle's theorem applied to $e^{bt}$ times the function. Eliminate all but one nonzero block by such operations and use the polynomial bound. This argument also gives linear independence since eliminating the other blocks preserves the chosen leading term up to a nonzero factor.
- For a continuous, nonzero function $V$ with finitely many sign changes, integrable in absolute value against every $e^{-zt}$ for $z>0$, its Laplace transform has at most that many zeros. Indeed a total of $k+1$ zeros with multiplicity for $k$ sign changes gives orthogonality to $k+1$ functions $t^j e^{-zt}$, taking consecutive powers starting at zero for each chosen root. Differentiation is justified by exponential domination. A nonzero linear combination vanishing at the $k$ changes exists and by the first count has only those simple zeros. Choose its sign to make its integral against $V$ strictly positive, a contradiction.

Let $b$ be the number of $r_i>\lambda$, at most $m-1$. Now
$$
 tF(t) U'(t)=\sum_i a_i[1+(\lambda-r_i)t]e^{-r_i t}.
$$
Applying $\prod_{r_i>\lambda}(D+r_i)^2$ leaves a strictly positive function. Each operation on a surviving term with rate at most $\lambda$ adds a positive multiple of its polynomial to the polynomial's derivative. Thus $U'$ has at most $2b$ zeros. Rolle gives at most $2b+1$ zeros of $U$, hence at most that many zeros of $L$ by the Laplace count. The equalities in (1) already use $2m-1$, so $b=m-1$ and every multiplicity is exact. Since $zL(z)=-\log z+O(1)$ at infinity, $L$ is negative above 1 and positive below 1 except at its double zeros. In particular
$$
 L'(1)<0,\qquad L''(r_i)>0\quad(i>1).
 \tag{2}
$$

### 2. Crossing direction

Keep $r_1=1$ fixed for now. The equalities in (1) have a smooth local solution in the $2m-1$ unknowns $a_i,r_{i>1}$ as functions of $\lambda$, even if we continue past feasibility of the last inequality. All differentiations under the integral are local with positive rates and weights bounded away from zero. Derivatives of $\log F$ are polynomially bounded in $t$ there since $e^{-r_i t}/F\le1/a_i$.

To see invertibility, take an infinitesimal variation in the kernel at fixed $\lambda$ and put $N_0=\sum_i(\dot a_i-a_i\dot r_i t)e^{-r_i t}$. The variation $Z_0$ of $L$ is the Laplace transform of $N_0/F$. We have $Z_0(r_i)=0$ and $Z_0'(r_i)=-L''(r_i)\dot r_i$ for $i>1$, with the value equation also at $i=1$. Hence
$$
 \int_0^\infty (N_0^2/F)\,dt
 =\sum_i\big[\dot a_i Z_0(r_i)+a_i\dot r_i Z_0'(r_i)\big]
 =-\sum_{i>1} a_iL''(r_i)\dot r_i^2\le0 .
$$
Linear independence gives the zero variation. Apply the implicit function theorem.

At $r_m=\lambda$ denote the branch derivatives by $v_i=dr_i/d\lambda$, including $v_1=0$. Suppose $v_m\ge1$. Move on the branch to multiplier $\lambda-\epsilon$, then dilate **all** rates and that multiplier by $k=e^{-c\epsilon}$ and replace the resulting undilated mixture $F_\epsilon(t)$ by $kF_\epsilon(kt)$. This preserves the contact equalities since $U(t)$ becomes $U_\epsilon(kt)$ and $L(z)$ becomes $L_\epsilon(z/k)/k$. The moving endpoint is only used in differentiating identities.

Write $A_i$ for the resulting rate velocities and $B_i$ for the velocities of rate minus multiplier. At $\epsilon=0$,
$$
 A_i=-v_i-cr_i,\qquad B_i=1-v_i-c(r_i-\lambda).
$$
Set $c_0=\max_i(-v_i/r_i)\ge0$ and take $c>c_0$ sufficiently close. Then all $A_i<0$, yet for an index $j$ attaining the maximum, $B_j>0$ since at $c_0$ it is $1+c_0\lambda$. We also have $B_m=1-v_m\le0$, so $j<m$.

Write $Z$ for the derivative of the dilated $L$ at fixed argument. It is the Laplace transform of $N/F$ where, for the dilated coefficient velocities $b_i$,
$$
 N(t)=\sum_i (b_i-a_i B_i t)e^{-r_i t}.
$$
The coefficient of $t$ in block $j$ is strictly negative. Differentiating the contacts, using (2), yields
$$
 Z(1)=-A_1 L'(1)<0,\qquad
 Z(r_i)=0,\quad Z'(r_i)=-A_i L''(r_i)>0\quad(i>1).
$$
Thus $Z$ has at least $2m-2$ distinct zeros. There are $m-1$ specified interior roots and a root strictly between each consecutive pair of rates. Also $Z$ is negative just below $r_m$. If $N/F$ tends to a positive constant or to positive infinity at infinity, $Z$ is positive near zero, giving at least $2m-1$ zeros.

Here is the sign detail needed when the zero count is saturated. Allow degree one for each block, except that the last may be restricted to degree zero. If $N$ has as many sign changes as the exponential polynomial bound permits, its eventual sign is determined by the linear coefficient in block $j$ and the allowed last degree. Indeed, eliminate all other blocks one factor $D+r_i$ at a time using their allowed degrees plus one. At each step the new zero bound drops by one and Rolle supplies all those roots strictly between consecutive roots of the preceding function. There are no other roots. Just after the last simple root of the preceding function the new function has the preceding function's eventual sign, by differentiating the exponentially weighted function there. Thus the eventual sign persists through all eliminations. The remaining linear coefficient has been multiplied by $(r_i-r_j)^2$ for each other full block, and also by $r_m-r_j<0$ **if the last block was restricted to degree zero**. Accordingly the sign is that of the linear coefficient for all full blocks, and its opposite for a restricted last block.

Apply this observation in the following cases.

- If $B_m<0$, $N/F$ tends to positive infinity. The Laplace count forces $2m-1$ sign changes of $N$. All blocks are allowed degree one. The negative linear coefficient in block $j$ contradicts the positive tail.
- If $B_m=0$, allow only degree zero in the last block. We need at least $2m-2$ sign changes. If $b_m=0$ even this is impossible by deleting the entire last block. If $b_m>0$ the positive tail requires one extra change. If $b_m<0$ the count saturates, and the single negative factor $r_m-r_j$ makes the required eventual sign positive, again impossible.

This proves $v_m<1$. The sign reversal in the degree-zero case is essential.

### 3. From local crossings to the whole power axis

Consider optimal laws at $P_n\to P>0$. They converge weakly in rate coordinates. Indeed, applying the row converse at $P$ gives
$$
 D(f_n\Vert f)\le C(P)+\lambda(P_n-P)-C(P_n)\to0.
$$
Thus output survival functions converge at each $t$, by Pinsker's inequality. These are $\int e^{-rt}\,d\mu_n(r)$ for the optimal rate laws. On the compactification $[0,1]$ they determine every weak limit, for example by polynomial approximation in $e^{-r}$, giving the asserted convergence without an atom at zero rate.

In particular $f_n(0)\to f(0)>0$ and $f_n(t)\to f(t)$. The bounds $f_n(0)e^{-t}\le f_n(t)\le1$ and convergence of $M_n,\lambda_n$ give uniform convergence of $L_n$ with two derivatives on compact positive rate intervals by dominated convergence. Each old interior atom persists in a neighborhood by weak convergence, and there is at most one there by strict local convexity from (2). At 1 the derivative excludes any second contact nearby. The strict sign elsewhere excludes further atoms away from zero rate. For rates below a fixed sufficiently small cutoff, Claim 1 allows at most one atom since the multipliers stay bounded away from zero. Thus locally there are $m$ or $m+1$ atoms. Any extra atom has rate tending to zero and mass tending to zero as the base power is approached. The persisting coefficients and rates converge to the old ones.

If $r_m<\lambda$, the local $m$-point branch passes (1) on both sides. For a given nearby power take its actual slope. The branch is optimal for that penalized objective and hence coincides with the true law by strict concavity in the output and identifiability of exponential mixtures. At $r_m=\lambda$, Claim 2 makes the same argument work for larger slopes (smaller powers). For smaller slopes the continued $r_m$ is strictly **above** the multiplier and the branch fails (1). An $m$-point optimizer would have to be that branch by convergence and local uniqueness. This leaves exactly $m+1$ atoms just to the right.

Every positive power therefore has a neighborhood with at most one change and only upward motion. A finite cover on each compact power interval proves Claim 3. At zero only the zero amplitude is feasible.

### 4. Size of the incoming atom

Approach a transition from larger powers and let $\lambda_0=C'(P_m)$. Denote the slowest persisting rate by $r\to\lambda_0$, its coefficient by $a$ with positive limit, and the new rate and coefficient by $s\to0$ and $b=Mps$. Put
$$
 d_0=r-\lambda>0,\quad w=r-s,\quad T=\log(a/b)/w,\quad k=sT .
$$
Positivity of $d_0$ follows from Claim 1 and $T\to\infty$. Uniformly for $t>0$,
$$
 U(t)=\log(at)-d_0 t+w(t-T)_+ + R(t),\qquad
 |R(t)|\le C_1 e^{-c_1 t}+e^{-w|t-T|}
$$
for fixed positive $C_1,c_1$. Indeed the faster persisting terms relative to $a e^{-rt}$ decay uniformly exponentially and $\log(1+e^u)-u_+\le e^{-|u|}$. The remainder integrates to $O(s)$ against $p_s$ even with the factor $1+st$ by boundedness of $(1+st)e^{-st}$.

Integrate against $p_s$ and $(st-1)p_s$, both giving zero by the double contact. With $A=\log(1/s)+\log a-\gamma$ this yields
$$
 d_0/s=A+(w/s)e^{-k}+O(s)
      =1+(1+k)(w/s)e^{-k}+O(s).
$$
Here $\mathbb E[(E-1)\log E]=1$ by integration by parts and the two hinge integrals follow by shifting $st$ by $k$. In particular $wke^{-k}=s(A-1+O(s))$. The first equality and $d_0\to0$ imply $k\to\infty$. Taking logs gives $k-\log k\sim\log(1/s)$, hence $k\sim\log(1/s)$ and $(w/s)e^{-k}\to1$. Therefore
$$
 d_0\sim s\log(1/s),\qquad
 \log(1/p)=wk/s+\log(Ms/a)\sim\lambda_0\log(1/s)/s.
$$

Finally omit the new term from $F$ while keeping all persisting parameters unchanged. The perturbation to the contact equations at persisting rates is $O(\sqrt b)$, since the change in the logarithm is bounded by $2\sqrt{b/a}\exp((r-s)t/2)$ and the testing rates are at least $r$, bounded away from zero. The local inverse from Claim 2 (include $\lambda$ as an unchanged coordinate) gives $|d_0-\delta|=O(\sqrt b)=o(d_0)$, where $\delta=r_m^{\rm cont}(\lambda)-\lambda$. In fact $\delta\sim(1-v_m)(\lambda_0-\lambda)$. Substitution proves Claim 4.

### 5. Locating the first transition

At binary equality in (1) dilate the rates so that the slow rate and multiplier are both 1. Write $R=1+d$ for the fast rate and $K$ for the fast-to-slow coefficient ratio. Then
$$
 U(t)=\log(at)+g(t),\qquad g(t)=\log(1+K e^{-dt}).
$$
Choose $\log a=\gamma-\mathbb E_1 g$ for the slow contact. The fast contact and slow derivative reduce to
$$
 \mathbb E_R g-\mathbb E_1 g=\log(1+d),\qquad
 \mathbb E_1[(1-t)g]=1.
$$
Dilation back to fast rate 1 gives slow probability $R/(K+R)$ and $P=dR/(K+R)$.

The [certificate](code/first_transition.py) uses $q=K/(1+K)$,
$$
 W_n=q^n\prod_{j=1}^n\frac{jd}{1+jd},\quad
 H_n=\sum_{j=1}^n\frac1{1+jd},\quad V_n=(n+1+1/d)^{-1}.
$$
In these variables the residual vector is
$$
 G(d,K)=\left(\sum_{n\ge1}W_nV_n-\log(1+d),\quad
                 \sum_{n\ge1}W_n H_n/n-1\right).
$$
Indeed expand $g=\log(1+K)-\sum_{n\ge1}q^n(1-e^{-dt})^n/n$. The expectation of the power at rate $z$ is $\prod_{j=1}^n jd/(z+jd)$ by the beta integral. At $R$ its ratio to the value at 1 is $(1+1/d)V_n$. Differentiating in $z$ at 1 gives the second equation. For the Jacobian use $\partial_d W_n=W_nH_n/d$, $\partial_K W_n=nW_n/[K(1+K)]$, $\partial_d V_n=V_n^2/d^2$, and $\partial_d H_n=-\sum j/(1+jd)^2$.

On $4<d<5$, $49<K<50$, each summand and each first derivative is bounded absolutely by $4n(50/51)^n$, using $H_n\le n$, $|\partial_d H_n|\le n$ and $V_n\le1/n$. The log uses 100 terms of $2\operatorname{arctanh}(d/(2+d))$. The checker bounds the combined tails after 3000 series terms and the log truncation by $10^{-19}$ and rounds all interval operations outward on an integer grid of spacing $10^{-32}$.

For center $x=(4.546318000197313,49.527827820501834)$, box $D=[-10^{-10},10^{-10}]^2$ and
$$
 Q=\begin{pmatrix}9.485&-11.422\\112.24&16.70\end{pmatrix},
$$
the checker verifies $-QG(x)+(I-QG'(x+D))D\subset\operatorname{int}D$ by interval inclusion. The mean value formula and Brouwer's theorem give a fixed point of $y\mapsto y-QG(y)$ in $x+D$. Since $Q$ is nonsingular, this is a zero. Evaluating $dR/(K+R)$ on that box gives the claimed bounds.

By Claims 1–3 this is a binary optimizer at a genuine upward transition. Monotonicity and positivity of capacity rule out any smaller positive power with cardinality other than two, and any later return to two. Finally $C\le\log K^*$ and capacity is unbounded, so the single upward steps visit every integer from two on. Equivalently, for each $m\ge2$ adding $r_m=\lambda$ to the contact equations yields a unique ordered positive solution with $r_1=1$, by existence of the transition and uniqueness of the optimum and slope there.

## Verification

Run from the repository root with Python 3, standard library only.

```sh
python3 attempts/noncoherent-rayleigh-capacity/code/first_transition.py
```

The run returned `Fixed point certified. 0.4578432399 < P_2 < 0.4578432400`. The computation proves a root enclosure for Claim 5. Claims 1–4 use no numerical evidence. The proof is unrefereed. The problem has `lean_status: pending` and no paired Lean module. No formal resolution is claimed.

I checked the two signs in the crossing argument against the original convention $L\ge0$ for feasible rates, including the case of a constant or absent last block. The interval test uses the entire box for the Jacobian, with the log derivative evaluated exactly as a rational function. The threshold contradicts the problem page's approximate binary cutoff of 1.0. The proof uses neither that estimate nor the page's quadratic low-power remainder.

## Dead ends

The transform ordering in the earlier attempt permits loss of an atom for general measures. Tracking just the number of finite contacts also leaves an escape route at zero rate. Differentiating at fixed endpoint alone gives no a priori common sign for the motions of the interior contacts. The dilation in Claim 2 addresses precisely that sign issue. With an additional peak constraint the smallest admissible rate can itself be a boundary contact, so the interior derivative equations used here need not hold.

## References

- Prior attempt read in full, `2026-12-12-codex-new-r1-b.md`. Its Claims 1 and 3 concern ordered transforms and asymptotic lower growth. The proof here does not depend on those conclusions.
- [1] I. C. Abou-Faycal, M. D. Trott and S. Shamai, [The capacity of discrete-time memoryless Rayleigh-fading channels](https://doi.org/10.1109/18.923716), 2001. Checked the abstract for finiteness and the zero atom, also recalled in [2].
- [2] A. Favano, L. Barletta, A. Dytso and G. Kramer, [Non-Coherent Rayleigh Fading Channels: Properties of the Capacity-Achieving Input](https://re.public.polimi.it/retrieve/5e2e3d83-17d4-404c-811a-464b07960892/Capacity_Achieving_Distribution_Rayleigh_Fading___Final_Version%20%282%29.pdf), 2025. Checked the introduction, exponential model, KKT conditions (27)–(30), discussion around (34), oscillation method and (173). The necessary slow-rate inequality already appears there. Claim 1 uses it in the reverse direction given finitely many contact equations.
- [3] L. Barletta and A. Dytso, [On the Evolution of the Capacity-Achieving Input Support for the Amplitude-Constrained AWGN Channel](https://arxiv.org/pdf/2609.10039), 2026. Checked Remark 4 and the conclusion on multiplicity and local stability. The Rayleigh example there has an additional peak restriction.
- [4] R. R. Perera, K. Nguyen, T. S. Pollock and T. D. Abhayapala, [On Capacity of Non-Coherent Rayleigh Fading MIMO Channels](https://users.cecs.anu.edu.au/~thush/publications/p06_82.pdf), 2006. Checked the numerical comparison around Figs. 1–4. A comparison of simulated two- and three-point capacities cannot exclude the tiny probabilities in Claim 4.

I searched for noncoherent Rayleigh support evolution, monotonicity with average power alone, low-SNR binary optimality, and transition powers near 0.458. I found the earlier observations about abrupt changes and the necessary tail condition in [2], but no proof in the sources checked of the crossing direction, the resulting staircase, the entry asymptotics or this certified cutoff. Priority remains uncertain.
