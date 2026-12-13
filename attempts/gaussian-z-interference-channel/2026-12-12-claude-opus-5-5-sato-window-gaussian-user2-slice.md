---
problem: gaussian-z-interference-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Two findings and a reduction.

(i) **Catalog scope error.** The entry says $F_\mu$ is unknown for every $\mu\in(0,1)$. It also counts "an exact value of $F_\mu$ at one nontrivial $(\mu,P_1,P_2,a)$" as a resolution. Published results already give that value on two nonempty sub-intervals of $(0,1)$:

- $\mu\ge\mu_S:=g(1+P_1)/(1+gP_1)<1$, at Sato's corner (Sato 1978 and Kramer 2004, as stated in Costa–Nair–Ng, ITA 2017);
- $0<\mu\le 1/\lambda_2$, at Costa's corner (Gohari–Nair–Ng, ISIT 2021, Prop. 1).

The genuinely open set is a window strictly inside $(0,1)$. I bracket it numerically and propose a corrected statement.

(ii) **Gaussian-user-2 slice (main theorem).** Suppose user 2's super-letter input is i.i.d. $\mathcal N(0,P_2)$ and user 1's $n$-letter input is arbitrary. Costa's concavity of entropy power then shows that the weighted multi-letter rate is at most the **single-phase Gaussian superposition** value $S_{\rm Sup\text{-}GS}(\lambda)$, for every weight. A superposition code attains the bound. In this slice, therefore, the whole boundary is known: user-1 power control and noisebergs never help, and the slope at Sato's point is $T_1=k(1-g+P_2)/P_2>k$.

(iii) **Consequence.** Any gap between capacity and Gaussian superposition comes from user 2 (the interfered user) using non-i.i.d.-Gaussian signalling: power control or non-Gaussian inputs. User 1's signalling never contributes to it.

A Hermite-3 analysis at Sato's point shows that non-Gaussian treating-interference-as-noise (TIN) strictly beats the Sato value for $\lambda\in(k^3,T_1]$. On a $50^3$ parameter grid, however, $k^3$ always exceeds the Gaussian HK Sato slope, so this route does not refute Gaussian HK optimality (dead end). The interior of the window remains open.

## Approach

**Direct attempt.** The cleanest nontrivial target is the slope of the capacity region at Sato's corner. Write $\lambda_S(\mathcal C)$ for the largest $\lambda$ such that $R_1+\lambda R_2$ is maximised at Sato's point; this is the catalog's $\mu=1/\lambda$. It is bracketed as
$$k\le\lambda_S(\mathcal C)\le\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$$
(Costa–Nair–Ng, ITA 2017, Thm 5; the review of Costa–Nair–Ng, *Entropy* 2024, Remark 2, says that no matching converse is known). Determining $\lambda_S(\mathcal C)$ would give $F_\mu$ on a new interval of $\mu$.

I wrote the Fano bound as a functional of three entropies of $X_1$ observed through three Gaussian noise levels. That functional has a sharp three-point bound by Costa's EPI if, and only if, user 2's input is isotropic Gaussian. This produced the slice theorem. It also isolated the obstruction for general $X_2$ (Dead end 1).

**Fallback.** I make the catalog correction precise, prove the slice theorem completely, and map the remaining window numerically.

## Claims

Notation: $g=a^2\in(0,1)$, $C(x)=\frac12\log(1+x)$ (nats), weights $R_1+\lambda R_2$ with $\lambda=1/\mu$. Also
$$k=\frac{1+gP_1}{g(1+P_1)},\qquad T_1=k\,\frac{1-g+P_2}{P_2},\qquad \lambda_2=1+\frac{(1+P_2)(1-g)}{gP_2}\cdot\frac{(1+\sqrt{1+P_2})^2}{P_2}.$$
$\beta^*$ is the positive root of $\psi(\beta)=\beta A+\log(1-c\beta)$, where $A=\log\bigl(1+\frac{P_2}{1+gP_1}\bigr)-\frac{(1-g)P_2}{(1+gP_1)(1+gP_1+P_2)}$ and $c=\frac{P_2}{k(1+gP_1+P_2)}$ (Costa–Nair–Ng, ITA 2017, Thm 5).

1. **[proved]** (Sato support; classical.) For every $\mu\ge\mu_S=1/k=g(1+P_1)/(1+gP_1)$,
   $$F_\mu=\mu\,C(P_1)+C\Bigl(\frac{P_2}{1+gP_1}\Bigr).$$
   Since $\mu_S<1$, this settles $F_\mu$ on the nonempty interval $[\mu_S,1)$.
2. **[proved]** (Costa-corner support; Gohari–Nair–Ng, ISIT 2021, Prop. 1, which improves Gohari–Nair, IEEE TIT 2022 for $a^2<1/2$.) For every $0<\mu\le1/\lambda_2$,
   $$F_\mu=\mu\,C\Bigl(\frac{gP_1}{1+P_2}\Bigr)+C(P_2).$$
3. **[proved]** (Catalog scope error.) By Claims 1–2, the acceptance criterion as written is already met by published results at every $(P_1,P_2,a)$, with $\mu$ on both sides of the window. The statement "for $\mu\in(0,1)$ the HK inner bound … does not match the outer bounds" is false on $(0,1/\min(\lambda_1,\lambda_2)]\cup[\mu_S,1)$.
   - The open set is the window $W=(\mu_C,\mu_S')$, where $\mu_C=1/\lambda_C(\mathcal C)$ and $\mu_S'=1/\lambda_S(\mathcal C)$ are the unknown corner slopes of the capacity region.
   - It is bracketed by $1/\min(\lambda_1,\lambda_2)\le\mu_C\le1/\lambda_0$ and $1/\lambda_S(\text{HK-GS})\le\mu_S'\le\mu_S$.
   - A suggested corrected statement is in Details §3.
4. **[proved]** (Gaussian-user-2 slice; main theorem.) Fix $n\ge1$, any $X_1^n$ with $\mathbb E\|X_1^n\|^2\le nP_1$, and $X_2^n\sim\mathcal N(0,sI_n)$ independent of it, with $0\le s\le P_2$. Then for every $\lambda\ge0$,
   $$\frac1n\bigl[I(X_1^n;Y_1^n)+\lambda I(X_2^n;Y_2^n)\bigr]\le S_{\rm Sup\text{-}GS}(\lambda;P_1,P_2),$$
   where
   $$S_{\rm Sup\text{-}GS}(\lambda)=\max_{\alpha\in[0,1]}\ \max\{R_1+\lambda R_2:(R_1,R_2)\in\mathcal P_\alpha\}$$
   and $\mathcal P_\alpha$ is the single-phase Gaussian superposition polytope:
   $$R_1\le C(P_1),\qquad R_2\le C\Bigl(\frac{P_2}{1+g\alpha P_1}\Bigr),\qquad R_1+R_2\le C(\alpha P_1)+C\Bigl(\frac{P_2+g(1-\alpha)P_1}{1+g\alpha P_1}\Bigr).$$
   This is $S_{\rm Sup-GS}$ of Nair–Zhao, ISIT 2026, Prop. 1. Equality is attained asymptotically by a Han–Kobayashi superposition code whose user-2 codebook is i.i.d. $\mathcal N(0,P_2)$. So the slice
   $$\mathcal R_{G2}=\overline{\bigcup_{n,P_{X_1^n}}}\Bigl\{(R_1,R_2):R_1\le\tfrac1nI(X_1^n;Y_1^n),\ R_2\le\tfrac1nI(X_2^n;Y_2^n),\ X_2^n\sim\mathcal N(0,P_2I_n)\Bigr\}$$
   has support function exactly $S_{\rm Sup\text{-}GS}$.
5. **[proved]** (Corollaries of Claim 4.)
   - (a) For fixed $P_2$ and $\lambda$, $P_1\mapsto S_{\rm Sup\text{-}GS}(\lambda;P_1,P_2)$ is concave. So user-1 power control alone never helps.
   - (b) In the slice, the slope at Sato's corner is $T_1>k$ and the slope at Costa's corner is $(P_2+1-g)/(gP_2)$. $F^{G2}_\mu$ is explicit for every $\mu$.
   - (c) Suppose some weighted sum of the capacity region exceeds $S_{\rm Sup\text{-}GS}(\lambda)$. Then every multi-letter input pair witnessing the excess has $X_2^n$ not of the form $\mathcal N(0,sI_n)$. In particular, the improvement in Nair–Zhao, ISIT 2026, Thm 4 must perturb $X_2$, and it does ($c_3\neq0$ there).
6. **[sketch]** (Hermite-3 TIN at Sato's point.) Let $\lambda\in(k^3,T_1]$. Then single-letter TIN with non-Gaussian, variance-preserving inputs ($X_1$ and $X_2$ perturbed along $H_3$ with matched coefficients, plus a small $H_6$ for positivity) strictly exceeds the Sato value of $R_1+\lambda R_2$. Hence $\lambda_S(\mathcal R_{\rm Sup})\le k^3$. This interval is nonempty iff $k^2<1+(1-g)/P_2$, which is exactly the parameter condition of Nair–Zhao Thm 4. Under it, the slope of the single-phase non-Gaussian superposition region at Sato's corner is already strictly below its Gaussian value $T_1$. This is a mild endpoint extension of their interior statement.
7. **[numerical evidence]** On the grid $P_1\in[10^{-2},10^4]$, $P_2\in[10^{-3},10^4]$ (log-spaced, 50 points each) and $g\in[0.005,0.995]$ (50 points), we always have $k^3>\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$. The relative margin is at least $5\times10^{-7}$, approached as $g\to1$. Consequently, Claim 6 never certifies $\lambda_S(\mathcal C)<\lambda_S(\text{HK-GS})$, so it does not refute Gaussian HK optimality.
8. **[heuristic]** For superposition-type (codebook, "degree-1") structure of $X_1$, a non-Gaussian $X_2$ cannot recover the entropy deficit of $Y_2$ (Dead end 1). Local degree-$m$ Hermite structure only acts for $\lambda>k^m\ge k^3$. Together these suggest $\lambda_S(\mathcal C)=\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$. I have no proof.

## Details

### 1. Sato support (Claim 1)

Use Costa's degraded form: $Y_1=X_1+Z_1$ and $\tilde Y_2=Y_2/a=X_1+X_2/a+G_{1/g}$, where $G_s\sim\mathcal N(0,sI)$. Only receiver marginals matter. By Fano,
$$n(R_1+\lambda R_2-\epsilon_n)\le h(X_1+G_1)-h(G_1)+\lambda\bigl[h(\tilde Y_2)-h(X_1+G_{1/g})\bigr].$$

Define $\tau$ by $h(X_1+G_1)=\frac n2\log2\pi e(1+\tau)$; then $0\le\tau\le P_1$ by maximum entropy. The EPI gives $h(X_1+G_{1/g})\ge\frac n2\log2\pi e(\tau+1/g)$, and maximum entropy gives $h(\tilde Y_2)\le\frac n2\log2\pi e(P_1+(1+P_2)/g)$. Hence
$$R_1+\lambda R_2\le\tfrac12\bigl[\log(1+\tau)-\lambda\log(1+g\tau)\bigr]+\tfrac\lambda2\log(1+gP_1+P_2).$$
The bracket has derivative sign $(1+g\tau)-\lambda g(1+\tau)$. This is $\ge0$ on $[0,P_1]$ iff $\lambda\le k$. So the maximum is at $\tau=P_1$, which gives the Sato value, and TIN achieves it. Translating to $\mu=1/\lambda\ge1/k$ gives Claim 1. The same statement is item (i) of Costa–Nair–Ng, ITA 2017, credited to Sato and Kramer.

### 2. Costa support (Claim 2)

Gohari–Nair–Ng, ISIT 2021, Prop. 1: for $\lambda\ge\lambda_2$, $R_1+\lambda R_2\le C(gP_1/(1+P_2))+\lambda C(P_2)$ for every achievable pair. The proof uses their Theorem 1 with $\mu=\lambda-1\ge\mu_1$.

The power condition $\mathbb E\|X_2\|^2/n=P_2/g$ is used with equality. If a code has less power, add independent Gaussian noise to $X_2$: this only increases the positive term $\mu h(Y_2)$ and leaves the other terms unchanged, so the bound still holds. Costa's corner point is HK-achievable, so the bound is tight and $F_\mu$ is as stated for $\mu\le1/\lambda_2$. They also quote $\lambda_1$ (Gohari–Nair TIT 2022). The supports are known for $\lambda\ge\min(\lambda_1,\lambda_2)$.

### 3. Window and proposed correction (Claim 3)

Output of `code/zic_slice_and_window.py`, part (B). Here $\mu$ is the catalog weight on $R_1$.

| $P_1$ | $P_2$ | $a^2$ | outer Costa support up to $\mu$ | HK-GS Costa slope $1/\lambda_0$ | HK-GS Sato slope $1/\lambda_S(\text{HK-GS})$ | Sato support from $\mu_S=1/k$ |
|---|---|---|---|---|---|---|
| 1 | 1 | 0.25 | 0.0278 | 0.1429 | 0.2419 | 0.4000 |
| 1 | 1 | 0.5 | 0.0790 | 0.2814 | 0.5097 | 0.6667 |
| 2 | 2 | 0.5 | 0.1516 | 0.4000 | 0.6330 | 0.7500 |
| 10 | 10 | 0.5 | 0.3279 | 0.4762 | 0.8772 | 0.9167 |
| 10 | 1 | 0.3 | 0.0355 | 0.1536 | 0.7007 | 0.8250 |
| 1 | 4 | 0.8 | 0.5500 | 0.7619 | 0.8466 | 0.8889 |
| 100 | 100 | 0.1 | 0.0827 | 0.0991 | 0.9100 | 0.9182 |

Reading the table:

- $F_\mu$ is known exactly for $\mu$ at most the first numeric column, and for $\mu$ at least the last column.
- For $\mu$ between the HK-GS Costa slope and the HK-GS Sato slope, HK-GS has curved support; there the question is HK-GS versus outer bounds.
- In the two gaps next to the known intervals, HK-GS still sits at a corner but no converse is known.

The formula $\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$ was cross-checked by brute force (`code/zic_bsato_bruteforce.py`). That check tests the concave-envelope tangency condition (Costa–Nair–Ng Lemma 3) on a $(q_1,q_2)$ power grid. The grid estimates are 1.9690, 1.5839, 1.4283, 1.1814, against the formula values 1.9619, 1.5799, 1.4272, 1.1813. The grid can only miss violations, so its estimates are upper estimates. They agree to grid resolution.

**Proposed corrected statement (for a separate statement-fix PR; not made here).** Replace "Determine $F_\mu$ for $\mu\in(0,1)$ … an exact value at one nontrivial $(\mu,P_1,P_2,a)$ would count" by:

> Determine $F_\mu$ for some $\mu$ in the open window $(1/\min(\lambda_1,\lambda_2),\,g(1+P_1)/(1+gP_1))$ that is not already settled by a corner support. Equivalently, determine either corner slope of $\mathcal C_Z$, e.g. decide whether $\lambda_S(\mathcal C_Z)=\min(T_1,\beta^*)$, or decide whether $\mathcal C_Z$ equals HK-GS.

"What is known" should list Claims 1–2 and the 2023–2026 work: the noiseberg theorem (Costa–Gohari–Nair–Ng 2023); the Gohari–Nair–Zhao 2024 outer bound; Nair–Zhao 2025 and 2026; and Khandani's unverified arXiv:2501.14941 claim. Nair–Zhao 2026, Remark 2, report that they could not verify parts of the Khandani claim; I did not read it.

### 4. Proof of the slice theorem (Claim 4)

It suffices to treat $s=P_2$: for $s<P_2$ the argument below runs verbatim with $P_2$ replaced by $s$, and $S_{\rm Sup-GS}$ is nondecreasing in $P_2$ (every right-hand side of $\mathcal P_\alpha$ is). For $t>0$ let
$$N(t)=\frac{1}{2\pi e}\exp\Bigl(\tfrac2n h(X_1^n+G_t)\Bigr).$$
Only receiver marginals matter, so receiver 2 sees $X_1+G_{(1+P_2)/g}$ after scaling by $1/a$, because $X_2/a+G_{1/g}\sim G_{(1+P_2)/g}$. Fano gives
$$R_1+\lambda R_2-o(1)\le\tfrac12\log x+\tfrac\lambda2\log\frac zy,\qquad x=N(1),\ y=N(1/g),\ z=N\bigl(\tfrac{1+P_2}{g}\bigr).$$
For the inequality of Claim 4 itself the $o(1)$ is absent: the left side there is already the mutual-information expression.

**Constraints on $(x,y,z)$.**

- (a) Costa's EPI (Costa 1985; Villani 2000): $N$ is concave on $(0,\infty)$. Chord slopes therefore decrease, so
  $$z\le y+\frac{P_2}{1-g}(y-x).$$
  Also, since $N(0^+)\ge0$, the chord over $(0,1]$ has slope at least that over $[1,1/g]$, which gives $y\le x/g$.
- (b) EPI: $y\ge x+1/g-1$.
- (c) Maximum entropy with $\mathbb E\|X_1\|^2\le nP_1$: $x\le1+P_1$ and $z\le M_3:=P_1+(1+P_2)/g$.
- Also $x\ge1$.

**Upper bound.** Since $\lambda\ge0$, the bound is at most $\sup F$ over the feasible $(x,y)$, where
$$F=\tfrac12\log x+\tfrac\lambda2\log\frac{z^*}{y},\qquad z^*=\min\Bigl(M_3,\ y+\frac{P_2(y-x)}{1-g}\Bigr).$$

**Every feasible $(x,y)$ is a superposition point.** Fix a feasible $(x,y)$ and set
$$m=\frac{(y-x)\,g}{1-g}\in[1,x],\qquad p=\frac xm-1\in[0,P_1],\qquad \alpha=\frac p{P_1}.$$
Here $m\ge1$ by (b) and $m\le x$ by (a). Then
$$R_1=\tfrac12\log x=\tfrac12\log m+C(p)\le C(P_1)$$
by (c). From $y=m(1+gp)/g$ and $y+\frac{P_2(y-x)}{1-g}=m(1+gp+P_2)/g$ we get
$$R_2=\tfrac12\log\frac{z^*}{y}=\min\Bigl\{C\Bigl(\frac{P_2}{1+gp}\Bigr),\ \tfrac12\log\frac{1+gP_1+P_2}{1+gp}-\tfrac12\log m\Bigr\}.$$
So $R_2\le C(P_2/(1+gp))$, and
$$R_1+R_2\le C(p)+\tfrac12\log\frac{1+gP_1+P_2}{1+gp}=C(p)+C\Bigl(\frac{P_2+g(1-\alpha)P_1}{1+gp}\Bigr).$$
Hence $(R_1,R_2)\in\mathcal P_\alpha$, and $F\le S_{\rm Sup-GS}(\lambda)$.

**Achievability.** Use $X_1=U+V$ with a Gaussian cloud of rate $\frac12\log m$ and power $(1-\alpha)P_1$, and Gaussian private power $p$. User 2 uses an i.i.d. $\mathcal N(0,P_2)$ codebook. Receiver 2 decodes the cloud non-uniquely. This gives exactly the vertices of $\mathcal P_\alpha$, and its entropy-power profile $N(t)=\min(m(p+t),P_1+t)$ is piecewise linear, which makes (a) tight. Every vertex of every $\mathcal P_\alpha$ is reached this way; the converse map above is onto. So the support function of $\mathcal R_{G2}$ equals $S_{\rm Sup-GS}$. $\square$

### 5. Corollaries (Claim 5)

- (a) Concatenate two independent blocks in which $X_1$ has powers $P'$ and $P''$ and $X_2$ is i.i.d. $\mathcal N(0,P_2)$ throughout. All three entropies are additive over the blocks, so the slice contains the average of the two weighted sums. Claim 4 bounds the result by $S_{\rm Sup-GS}$ at the average power. Numerical midpoint test, part (A2): maximum violation $0$ over 300 random instances.
- (b) Differentiate $\mathcal P_\alpha$ at $\alpha=1$ and $\alpha=0$; this is formula (6) of Nair–Zhao at $\alpha\in\{0,1\}$.
- (c) Claim 4 is the contrapositive.

### 6. Hermite-3 computation (Claim 6, sketch)

At the Sato point ($\alpha=1$, no cloud), perturb $X_1\sim g^{(P_1)}(1+\epsilon bH_3+\epsilon\delta H_6)$ and $X_2\sim g^{(P_2)}(1+\epsilon cH_3+\epsilon\delta' H_6)$. These perturbations preserve mean and variance.

By Nair–Zhao Lemma 2, items 2, 4 and 5 (the cross terms are $H_6$ and higher, with no $H_2$), the $\epsilon^2$ change of $I(X_1;Y_1)+\lambda I(X_2;Y_2)$ is
$$-\tfrac{\epsilon^2}{2}\Bigl[b^2\rho_1^3+\lambda\bigl(b\rho_3^{3/2}+c\rho_4^{3/2}\bigr)^2-\lambda b^2\rho_2^3\Bigr]+O(\delta^2\epsilon^2)+O(\epsilon^3),$$
where
$$\rho_1=\frac{P_1}{1+P_1},\quad \rho_2=\frac{gP_1}{1+gP_1},\quad \rho_3=\frac{gP_1}{S},\quad \rho_4=\frac{P_2}{S},\quad S=1+gP_1+P_2.$$
Choose $c=-b(\rho_3/\rho_4)^{3/2}$. The bracket becomes $b^2(\rho_1^3-\lambda\rho_2^3)$, which is $<0$ iff $\lambda>(\rho_1/\rho_2)^3=k^3$. For $\lambda\le T_1$ the Gaussian optimum is the Sato point, so the perturbation beats it.

The interval $(k^3,T_1]$ is nonempty iff $k^2<(1-g+P_2)/P_2$. This is Nair–Zhao's Theorem 4 condition $1/k>\sqrt{P_2/(P_2+1-g)}$ at $\alpha=1$.

The label is [sketch] because the $O(\epsilon^3)$ remainder control is taken from their Lemma 2, not re-proved here.

## Verification

- `code/zic_slice_and_window.py`, log in `code/zic_slice_and_window.log`:
  - (A) The three-point program of §4, maximised on a $2001^2$ grid plus Nelder–Mead refinement, equals $S_{\rm Sup-GS}$ to $3.8\times10^{-15}$. This covers 12 random $(P_1,P_2,g)$ with $P_i\in[0.2,20]$, $g\in[0.05,0.95]$, each at $\lambda\in\{0.5,1,1.5,2.5,4,8\}$.
  - (A2) Concavity in $P_1$ (Claim 5a): no violation in 300 random midpoint tests.
  - (B) The window table.
  - (C) The $k^3$ grid of Claim 7.
- `code/zic_bsato_bruteforce.py`, log in `code/zic_bsato_bruteforce.log`: independent brute-force check of $\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$ at five parameter points (§3; fifth point (3, 0.5, 0.6): 1.3383 vs 1.3379).
- These are floating-point checks of statements that are proved analytically (Claims 4–5), or that are explicitly numerical (Claim 7). None is used as a proof.
- No Lean was run, as the task required. The entry has `lean_status: pending` and no frozen statement. The closest frozen object is `InfoTheory.Problems.GaussianInterferenceChannel.Statement` (two-sided, $a,b\ge0$). The Z case $b=0$ of its HK region with coded time-sharing is the HK-GS region used here, so Claim 4 bears on that statement only through Claim 5(c).

## Dead ends

1. **Extending the three-point bound to general $X_2$.** For arbitrary $X_2$,
   $$I(X_2;X_2+N)-I(X_{2,G};X_{2,G}+N)\le D(N+X_{2,G}\,\|\,\text{Gaussian})=:D_3,$$
   by maximum entropy. Adding $\lambda D_3$ to the slice bound cancels $z$ entirely and returns the separated EPI bound, i.e. slope $k$.
   - Locally the loss is real: for an $H_3$-perturbed $N$, a matched $H_3$ perturbation of $X_2$ recovers all of $D_3$.
   - Recovering $D_3$ fails for codebook structure ($h(X_2+U+G)\le h(X_2+G)+nR_u$).
   - Any improvement of $k$ must therefore separate the "degree-1" codebook structure from local Hermite structure. I found no inequality that does this.
2. **Vector Costa EPI for power-controlled Gaussian $X_2$.** With $X_2^n\sim\mathcal N(0,K_2)$ and $K_2$ diagonal, the Liu–Liu–Poor–Shamai vector Costa EPI (arXiv:0903.3024) gives
   $$y\ge|I-A|^{1/n}x+|A|^{1/n}z,\qquad A=\tfrac{1-g}{g}\bigl(\tfrac{1-g}{g}I+K_2/g\bigr)^{-1}.$$
   This reproduces §4 when $K_2\propto I$. Once a phase has $X_2$ silent, as in the noiseberg/$\beta^*$ phase, $|I-A|=0$ and the bound becomes useless. Per-phase decomposition also fails, because $-\lambda h(X_1+G_{1/g})$ is not superadditive when $X_1$ codes across phases.
3. **Non-Gaussian local perturbation as a disproof route.** Claim 6 beats Sato for $\lambda>k^3$. Claim 7 shows that HK-GS has already left Sato at $\beta^*<k^3$ on the whole grid. Near $\lambda=k^3$ the Hermite gain is of higher order, whereas the HK-GS gain beyond $\beta^*$ is first order. So the local route cannot beat HK-GS there.

## Novelty check

**Where I looked.**

- The PDFs of Costa–Nair–Ng, ITA 2017.
- Gohari–Nair–Ng, ISIT 2021.
- Costa–Gohari–Nair–Ng, ISIT 2023 (noiseberg).
- Gohari–Nair–Zhao, ISIT 2024.
- Nair–Zhao, ISIT 2025 and ISIT 2026 (Gau-Her).
- The Costa–Nair–Ng review in *Entropy* 2024 (author file Nois-rev.pdf).
- Liu, arXiv:2209.00163.
- Web searches on Sato-corner slopes and on Costa's EPI with Gaussian interfered user.

**What is new and what is not.**

- Claims 1–2 are published; only the catalog-error observation (Claim 3) and the window table are new to this repository.
- The functional fact behind Claim 4 is known in spirit. Liu, Remark 1, states that "X2 being Gaussian implies that Gaussian X1 is optimal", via the doubling trick (Costa–Nair–Ng–Wang 2020) or Costa's EPI (Beigi–Liu–Nair–Yazdanpanah 2016). I did not read BLNY 2016 directly.
- What I did not find stated:
  - the operational slice formulation;
  - the conclusion that the extremiser is **single-phase** superposition, with no user-1 power control (Claim 5a);
  - the three-point chord proof, which is tight exactly on superposition profiles $N(t)=\min(m(p+t),P_1+t)$;
  - the explicit slice slopes.
- Claim 6 is a small endpoint extension of Nair–Zhao Thm 4.
- No priority claim beyond these points.

**Paper-worthiness.** Low as it stands: at most a short Note. The slice theorem is clean, but it is close to known observations, and the central question (the capacity slope at either corner for general $X_2$) is untouched.

## References

- Prior attempt: `attempts/gaussian-z-interference-channel/2026-12-12-codex-new-r1-g.md`. It notes that corner supports cover some $\mu<1$; Claim 3 makes that a catalog-scope finding. Its Liu/CGNN Conjecture-2 counterexample is complementary: it concerns a separated functional, which is unrelated to the slice.
- Related: `attempts/gaussian-interference-channel/2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`, for the HK-GS definition with coded $Q$ and the literature survey.
- M. H. M. Costa, "On the Gaussian interference channel," IEEE TIT 31(5), 1985.
- M. H. M. Costa, "A new entropy power inequality," IEEE TIT 31(6), 1985.
- C. Villani, "A short proof of the concavity of entropy power," IEEE TIT 46(4), 2000.
- H. Sato, IEEE TIT 24(5), 1978.
- G. Kramer, IEEE TIT 50(3), 2004.
- M. Costa, C. Nair, D. Ng, "On the Gaussian Z-interference channel," ITA 2017 (Thm 5 and §I-A(i)).
- A. Gohari, C. Nair, D. Ng, "An information inequality motivated by the Gaussian Z-interference channel," ISIT 2021 (Thm 1, Prop. 1).
- A. Gohari, C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," IEEE TIT 68(2), 2022.
- M. Costa, A. Gohari, C. Nair, D. Ng, "A proof of the noiseberg conjecture for the Gaussian Z-interference channel," ISIT 2023.
- A. Gohari, C. Nair, J. Zhao, "On the capacity region of some classes of interference channels," ISIT 2024.
- C. Nair, J. Zhao, "Proof of a conjecture on the Gaussian signaling region for the Gaussian Z-interference channel," ISIT 2025.
- C. Nair, J. Zhao, "On the local optimality of Gaussian distributions for the Han–Kobayashi inner bound for the Gaussian Z-interference channel," ISIT 2026 (Prop. 1, Thm 4, Lemma 2), author PDF.
- M. Costa, C. Nair, D. Ng, "Critical points in the noiseberg achievable region of the Gaussian Z-interference channel," *Entropy* 26(11):898, 2024 (Thm 1, Remarks 2–3).
- J. Liu, "Stability of the Gaussian stationary point in the Han–Kobayashi region for Z-interference channels," arXiv:2209.00163 (Remark 1, Thm 8).
- R. Liu, T. Liu, H. V. Poor, S. Shamai, "A vector generalization of Costa's entropy-power inequality with applications," arXiv:0903.3024.
- A. K. Khandani, arXiv:2501.14941 (claimed; not read; see Nair–Zhao 2026, Remark 2).
