---
problem: vector-gaussian-multiterminal-source-coding
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I tried to prove the referee's conjecture (Claim 8 of `2026-12-13-claude-opus-5-5-referee.md`). It says that at the Gaussian Berger–Tung (BT) sum-rate optimum, the Wang–Chen (2014, Thm 5, $\alpha=(1,1)$) certificate with a full multiplier $M'$ always exists. There are three outcomes.

1. **A new theorem (vector–scalar).** When one terminal is scalar ($d_2=1$, any $d_1$), Gaussian BT achieves the minimum sum rate for every $\Sigma\succ0$, $D_1\succ0$ and $D_2>0$. In fact every KKT point of the Gaussian program is certified, so every KKT point is a global minimiser.
   - This covers all of $\mathcal D_3$ for $d_2=1$.
   - That includes optima where neither test precision is nonsingular, which the rank-one theorem of `2026-12-12-claude-opus-5-5-rank-one-sumrate.md` does not reach. Part C below exhibits 21 such $\mathcal D_3$ instances.
   - The proof reduces the certificate to two facts: a "lens" characterisation, valid whenever $\operatorname{rank}C\le1$, and a Euclidean distance inequality. The inequality is closed by a monotonicity argument plus the cube identity of the rank-one attempt.
2. **Rank-one $\Sigma_{12}$ in general dimensions: an exact reduction.** The certificate exists if and only if one explicit operator-norm distance is $<1$ (the "if" is proved; the converse is proved for $\le1$). Numerically the distance is $<1$ in every sample. Proving this would settle the sum rate for all rank-one $\Sigma_{12}$; it remains a conjecture.
3. **The referee's conjecture is false as stated (numerical).** For full-rank $C$ in $d=2$:
   - some KKT data admit no certificate, and the failure is robust;
   - one realisation is a $\mathcal D_3$ instance whose BT point appears globally optimal, yet no certificate exists over all multipliers.

   So the Wang–Chen certificate route cannot settle all of $\mathcal D_3$. It remains open whether $\sup_Z$ of the Wang–Chen bound still reaches the BT value through a non-attained limit.

## Approach

I worked in the normalised coordinates of the earlier attempts:
- $E=\operatorname{Cov}(X|U)$ with $E_{kk}=I$ and $E_{12}=C$, $\sigma=\|C\|<1$;
- KKT data $L=\operatorname{diag}(L_1,L_2)\succeq0$ and $M_k=I-L_k-(JLJ)_{kk}\succeq0$, where $J=\begin{pmatrix}0&C\\C^\top&0\end{pmatrix}$, so that $\operatorname{bd}(ELE)=L+JLJ$.

The steps were:
1. Recast the full-$M'$ certificate as a matrix "sandwich" problem (Claims 1–2).
2. Characterise the inner feasibility problem exactly when $\operatorname{rank}C\le1$ (Claim 3).
3. Reduce to a distance problem (Claims 4–5).
4. Solve that problem for $d_2=1$ (Claim 6).

For general $C$ I ran three kinds of numerical work:
- SDP stress tests on extreme points of the KKT spectrahedron. These are the hard cases, because the certifiable set is convex (Claim 1).
- An adversarial Nelder–Mead search.
- Realisation of the failing data as source instances.

## Claims

1. **[proved]** *(Reformulation and convexity.)* Fix normalised KKT data $(C,L,M)$, and write $Q(Y)=\begin{pmatrix}I&Y\\Y^\top&I\end{pmatrix}$. The following are equivalent:
   - there exist a full $M'\succeq0$ with $\operatorname{bd}(M')=M$ and a block-diagonal $G_0$ with $0\prec G_0\preceq E$ and $ELE+M'-E+G_0\succeq0$ (the referee's generalised certificate, in the limiting form of `2026-12-12-codex-new-r1-a.md`);
   - there exist $Y$ with $Q(Y)\succeq ELE$, and $F\succeq0$ with $F_{12}=C$, $F_{kk}\prec I$ and $F\preceq Q(Y)$.

   The constraint $M'B=0$ is automatic. The set of KKT data admitting a certificate is convex, so it suffices to treat extreme points of the KKT spectrahedron.
2. **[proved]** *(Gram form; necessary "2E" condition.)* For $W=Y-C$, a matrix $F$ as in Claim 1 with $F_{22}=K$ exists if and only if
   $$[C\ W]^\top[C\ W]\preceq\operatorname{diag}(K,\,I-K)\quad\text{for some }0\prec K\prec I,$$
   up to the strict-inequality bookkeeping in Details. Consequently a certificate requires
   $$\exists\,Q:\quad \operatorname{bd}(Q)=I,\qquad ELE\preceq Q\preceq 2E,$$
   that is, $\|Y\|\le1$ and $\|Y-2C\|\le1$. Moreover $ELE\preceq E^2\preceq2E$ always holds.
3. **[proved]** *(Rank-one lens lemma.)* Let $\operatorname{rank}C\le1$ and $\|C\|<1$.
   - If $\|W+C\|<1$ and $\|W-C\|<1$, there is $0\prec K\prec I$ with $[C\ W]^\top[C\ W]\preceq\operatorname{diag}(K,I-K)-\varepsilon I$ for some $\varepsilon>0$.
   - Conversely, the Gram condition implies $\|W\pm C\|\le1$.

   For full-rank $C$ this characterisation is false; see Claim 10.
4. **[proved]** *(Lemma.)* For all normalised KKT data with $\|C\|<1$,
   $$\|c_1\|<1,\qquad c_1:=(ELE)_{12}=L_1C+CL_2.$$
   Numerically, $\|c_1\|\le2\sigma/(1+\sigma^2)$ appears to hold, but that bound is not claimed.
5. **[proved]** *(Rank-one reduction.)* Let $\operatorname{rank}\Sigma_{12}\le1$, so $\operatorname{rank}C\le1$. Put $\mathcal V=\{Y:Q(Y)\succeq ELE\}=c_1+\mathfrak B(M_1,M_2)$, where $\mathfrak B(M_1,M_2)=\{X:\begin{pmatrix}M_1&X\\X^\top&M_2\end{pmatrix}\succeq0\}$. Then:
   - $\operatorname{dist}_{\rm op}(2C,\mathcal V)<1$ implies that the certificate exists, so the KKT point is a global minimiser and Wang–Chen meets BT there;
   - conversely, a certificate implies $\operatorname{dist}_{\rm op}(2C,\mathcal V)\le1$.
6. **[proved]** *(Main theorem: vector–scalar sum rate.)* Let $d_2=1$ and $d_1\ge1$ arbitrary. Then for every $\Sigma\succ0$, $D_1\succ0$ and $D_2>0$:
   - $\min\{R_1+R_2:(R_1,R_2)\in\mathcal R^*\}=\min\{R_1+R_2:(R_1,R_2)\in\mathcal R^{\rm G}_{\rm BT}\}$;
   - every KKT point of the Gaussian sum-rate program is a global minimiser.

   By symmetry the same holds for $d_1=1$. This includes all of $\mathcal D_3$ and both-singular optima.
7. **[sketch]** *(Trace version.)* Claim 6 also holds for trace constraints $\mathbb E\|X_1-\hat X_1\|^2\le\delta_1$, $\mathbb E(X_2-\hat X_2)^2\le\delta_2$. The argument is that of Claim 3 of the rank-one attempt, but it needs no restriction on $\delta_2$.
8. **[conjectural]** *(General rank-one.)* For $\operatorname{rank}C\le1$ and all $d_1,d_2$, $\operatorname{dist}_{\rm op}(2C,\mathcal V)<1$ at every KKT point. By Claim 5 this would make BT sum-rate tight for all rank-one $\Sigma_{12}$, with no one-sidedness assumption.
9. **[heuristic]** *(The referee's Claim 8 fails, numerically.)*
   - *Abstract data.* For $C=\operatorname{diag}(0.99310,0.58275)$ there are normalised KKT data, given in code, at which no full-$M'$ certificate exists. The best attainable multiplier fraction is $\kappa^*=0.578$; a certificate needs $\kappa^*\ge1$. The failure persists when $L\to(1-\epsilon)L$ makes $M\succ0$ ($\kappa^*=0.815$ at $\epsilon=10^{-3}$), and Clarabel and SCS agree.
   - *A realised instance.* Realising these data with $\operatorname{rank}B_k=1$ gives a $\mathcal D_3$ instance with both precisions singular. All 150 DCA starts converge to within $3\times10^{-5}$ of the KKT point $B$. Every apparent improvement ($\le2\times10^{-7}$ nats) violates the distortion constraints at solver tolerance ($\sim10^{-6}$) and disappears after a feasibility repair. Yet the certificate SDP over **all** multipliers at $B$ is infeasible, with margin $t^*=0.0147$ (Clarabel and SCS agree).
   - *Consequence.* The full-$M'$ certificate does not exist at what is, numerically, the Gaussian optimum.
10. **[heuristic]** *(Stress tests and the obstruction.)*
    - *Random extreme points.* Over random extreme points of the KKT spectrahedron, I found no certificate failure in $d=(3,3)$, $(3,2)$ or $(4,4)$, nor for rank-one $C$ in $(3,3)$. The minimum $\kappa^*$ was $1.002$–$1.010$, and it tends to $1$ as $\sigma\to1$.
    - *Failures.* In $d=(2,2)$, failures appear only at $\sigma_{\max}\gtrsim0.99$: 1 of 147 random extreme points, and Nelder–Mead finds one at $\sigma_{\max}=0.993$. With $\sigma_{\max}\le0.995$, adversarial search finds $\min\kappa^*\approx1+2(1-\sigma_{\max})$.
    - *Why the rank-one route stops.* For full-rank $C$, the lens condition is not sufficient: the ratio of thresholds reached $1.19$. The worst-case dual block can have rank 2. So the rank-one route does not extend.

## Details

**Claim 1.** Put $Q=ELE+M'$. Then $\operatorname{bd}(Q)=\operatorname{bd}(ELE)+M=I$, and conversely any $Q\succeq ELE$ with $\operatorname{bd}Q=I$ gives $M'=Q-ELE$.

Next, set $F:=E-G_0$. This $F$ has off-diagonal block $C$, and:
- $G_0\preceq E\iff F\succeq0$;
- $ELE+M'-E+G_0=Q-F$;
- $G_0\succ0\iff F_{kk}\prec I$.

*$M'B=0$ is automatic.* $M'\succeq0$ forces $X=M'_{12}=M_1^{1/2}KM_2^{1/2}$ with $\|K\|\le1$. Then $XB_2=M_1^{1/2}KM_2^{1/2}B_2=0$, because $M_2B_2=0$ implies $M_2^{1/2}B_2=0$. Similarly $X^\top B_1=0$.

*Certificate.* With $M'$ in place of $M$, the certificate proof of Claim 1 of the rank-one attempt goes through. The limiting step $G=(1-\eta)G_0$ of the codex attempt then gives $\sup_Z\mathrm{WC}(Z)\ge f(B)$; its error term is $O(\eta)$ and needs $G_0\succ0$.

*Convexity.* For fixed $C$, every constraint is jointly linear in $(L,M,X,G_0)$.

**Claim 2.** Take $F=\begin{pmatrix}CK^{-1}C^\top&C\\C^\top&K\end{pmatrix}$, which is the minimal $F$ with $F_{22}=K$. Then
$$Q-F\succeq0\iff I-CK^{-1}C^\top-W(I-K)^{-1}W^\top\succeq0\iff [C\ W]^\top[C\ W]\preceq\operatorname{diag}(K,I-K).$$
The last step uses $XDX^\top\preceq I\iff X^\top X\preceq D^{-1}$.

*Necessity of $\|W\pm C\|\le1$.* Test the Gram inequality with the vectors $(v,\pm v)$:
$$\|(C\pm W)v\|^2\le v^\top Kv+v^\top(I-K)v=\|v\|^2.$$

*The "2E" form.* $\|Y\|\le1\iff Q(Y)\succeq0$, and $\|Y-2C\|\le1\iff 2E-Q(Y)\succeq0$.

*$ELE\preceq E^2\preceq2E$.* This follows from $L\preceq I$ (by the KKT equations) and $0\preceq E\preceq2I$.

**Claim 3.** Write $C=\sigma ef^\top$, $\omega=W^\top e$, $a=\sigma f$ and $R_0=I-C^\top C-W^\top W$. Then $C^\top W=a\omega^\top$, and
$$\|W\pm C\|\le1\iff R_0\succeq\pm(a\omega^\top+\omega a^\top).$$

*Construction.* Assume $R_0\succ0$ and set $K=C^\top C+K'$. The Gram condition becomes
$$\begin{pmatrix}K'&-a\omega^\top\\-\omega a^\top&R_0-K'\end{pmatrix}\succeq0.$$
Put $\tilde a=R_0^{-1/2}a$, $\tilde b=R_0^{-1/2}\omega$, and choose $K'=(\|\tilde b\|/\|\tilde a\|)\,aa^\top$; take $K'=0$ if $\tilde a$ or $\tilde b$ vanishes. After congruence by $R_0^{-1/2}$, the Schur complement condition reads
$$I\succeq\|\tilde a\|\|\tilde b\|\,(\hat a\hat a^\top+\hat b\hat b^\top),$$
whose largest eigenvalue is $\|\tilde a\|\|\tilde b\|+|\tilde a\cdot\tilde b|$. This equals $\max\lambda_{\max}\big(\pm(\tilde a\tilde b^\top+\tilde b\tilde a^\top)\big)\le1$, by the lens condition.

*Strict version.* Choose $\lambda$ with $\max\|W\pm C\|<\lambda<1$. Then $(C,W)/\lambda$ satisfies the strict lens, so $R_0(\lambda)\succ0$ and the construction gives $K_\lambda$. Here $C^\top C/\lambda^2\preceq K_\lambda\preceq I-W^\top W/\lambda^2$. Set
$$K=\lambda^2K_\lambda+\tfrac{1-\lambda^2}2I.$$
Then $\operatorname{diag}(K,I-K)\succeq[C\ W]^\top[C\ W]+\tfrac{1-\lambda^2}2I$ and $0\prec K\prec I$. It follows that $\|CK^{-1/2}\|<1$, so $F_{11}=CK^{-1}C^\top\prec I$.

For $d_2=1$ an explicit choice is $K=h=(1+s-\|W\|^2)/2$. In that case the Gram condition reads $(h-s)(1-h-\|W\|^2)\ge(C\cdot W)^2$, which is exactly $s+\|W\|^2+2|C\cdot W|\le1$.

**Claim 4.** Let $z=(x,y)$ with $x,y$ unit vectors. Then $x^\top c_1y=z^\top LJz$. Since $(I-J)L(I-J)\succeq0$,
$$2z^\top LJz\le z^\top(L+JLJ)z=z^\top(I-M)z\le2.$$

*Equality is impossible.* Equality forces three things:
- $Mz=0$;
- $L(I-J)z=0$;
- $(L+JLJ)z=z$.

Let $q=Lz=LJz$. Then $z=q+Jq=(I+J)q$, and $L(I-J^2)q=0$. Since $q\in\operatorname{range}L$, this gives $q^\top(I-J^2)q=0$. But $I-J^2\succeq(1-\sigma^2)I$, so $q=0$ and hence $z=0$, a contradiction.

So $\|c_1\|<1$, using compactness and the symmetry $y\to-y$.

**Claim 5.** Every $Y\in\mathcal V$ has $\|Y\|\le1$, because $Q(Y)\succeq ELE\succeq0$. Also $c_1\in\mathcal V$ (take $M'=\operatorname{diag}M$), with $\|c_1\|<1$ by Claim 4.

Suppose $Y_1\in\mathcal V$ has $\|Y_1-2C\|<1$. For small $\theta>0$, the point $Y_\theta=(1-\theta)Y_1+\theta c_1\in\mathcal V$ satisfies both $\|Y_\theta\|<1$ and $\|Y_\theta-2C\|<1$. Claim 3 applied to $W=Y_\theta-C$ then gives $F$, and Claim 1 gives the certificate.

The converse is Claim 2.

**Claim 6.** Here $d_2=1$, $C=\sigma e$ and $s=\sigma^2$. Write $\ell_1=e^\top L_1e$ and $\ell_2=L_2$. The KKT equations read
$$M_1=I-L_1-s\ell_2ee^\top\succeq0,\qquad m_2=1-\ell_2-s\ell_1\ge0.$$
Then $\mathcal V=c_1+\sqrt{m_2}\,M_1^{1/2}\mathbb B$ with $c_1=\sigma(L_1e+\ell_2e)$. This is a Euclidean ellipsoid, so
$$\operatorname{dist}(2C,\mathcal V)=\max_{\|u\|\le1}\Phi(u),\qquad \Phi(u)=u^\top(2C-c_1)-\sqrt{m_2\,u^\top M_1u}.$$
By Claim 5 it suffices to show $\Phi(u)<1$ for every unit $u$.

*Step 1 (an identity and a 2-D reduction).* We have
$$2C-c_1=\sigma\big(M_1e+(1-(1-s)\ell_2)e\big).$$
Write $u=\kappa e+\nu w$ with $w\perp e$ a unit vector and $\nu\ge0$. Only the compressions to $\operatorname{span}(e,w)$ matter:
$$L_1\to\begin{pmatrix}\ell_1&p\\p&r\end{pmatrix},\qquad M_1\to\begin{pmatrix}\alpha&-p\\-p&1-r\end{pmatrix},\qquad \alpha=1-\ell_1-s\ell_2.$$
The constraints are $\ell_1r\ge p^2$ and $\alpha(1-r)\ge p^2$. In these coordinates
$$\Phi=\sigma\big((2-\ell_1-\ell_2)\kappa-\nu p\big)-\sqrt{m_2\,u^\top M_1u}.$$
- If $\alpha=0$: then $p=0$ and $2-\ell_1-\ell_2=1-(1-s)\ell_2\le1$, so $\Phi\le\sigma<1$.
- Otherwise put $x=\sqrt\alpha$ and $y=\sqrt{m_2}$. Since $1-r\ge p^2/\alpha$, we get $u^\top M_1u\ge(\kappa x-\nu p/x)^2$. Also $|p|\le p^*:=x\sqrt{\ell_1/(x^2+\ell_1)}$, from $p^2\le\ell_1(1-p^2/\alpha)$.

Let $t=-\nu p$ and define
$$A:=\sigma(2-\ell_1-\ell_2)-xy,\qquad B:=(\sigma x-y)\sqrt{\ell_1/(x^2+\ell_1)}.$$
There are three cases:
- **(i) $\kappa\le0$:** $\Phi\le\sigma|p|\le\sigma<1$.
- **(ii) $\kappa>0$, $t\le0$:** maximising the concave piecewise-linear function $\sigma t-y|\kappa x+t/x|$ over $t\le0$ gives $\Phi\le\kappa\max\big(A,\ \sigma(1-(1-s)\ell_2)\big)\le\sigma$, using Step 2.
- **(iii) $\kappa>0$, $t>0$:** $\Phi\le A\kappa+B_+\nu\le\sqrt{A_+^2+B_+^2}$.

*Step 2 ($A\le\sigma$).* The KKT equations give $2-\ell_1-\ell_2=(2s+x^2+y^2)/(1+s)$. Using $1+s\ge2\sigma$,
$$(1+s)A\le\sigma\big(2s+(x-y)^2\big).$$
The conditions $\ell_1,\ell_2\ge0$ give $x^2\le1-s+sy^2$ and $y^2\le1-s+sx^2$. The map $y\mapsto\sqrt{1-s+sy^2}-y$ is decreasing, so $(x-y)^2\le1-s$. Hence $A\le\sigma$.

*Step 3 ($A_+^2+B_+^2<1$).* Fix $\ell_1$ and vary $\ell_2$; then $x$ and $y$ both decrease.
- $dA/d\ell_2=-\sigma+x/(2y)+sy/(2x)\ge0$ by AM–GM.
- On the set $\{\sigma x>y\}$, $d(\sigma x-y)/d\ell_2=-\sigma s/(2x)+1/(2y)>0$, because $x>y/\sigma\ge\sigma sy$. Also $\sqrt{\ell_1/(x^2+\ell_1)}=\sqrt{\ell_1/(1-s\ell_2)}$ increases. Hence $\{\sigma x>y\}$ is an up-set in $\ell_2$, and $B_+$ is nondecreasing.

So $A_+^2+B_+^2$ is nondecreasing in $\ell_2$, and its supremum is the limit at the right end of the $\ell_2$-interval. Two cases arise there.
- **The end is $x\to0$ with $y>0$:** then $\sigma x-y<0$ near the end, so by the up-set property $B_+\equiv0$, and the value is at most $s$.
- **The end is $y=0$ ($m_2=0$) with $x>0$:** the value is
  $$f(\ell_1)=s(1-(1-s)\ell_1)^2+\frac{s(1-s)\ell_1(1-(1+s)\ell_1)}{1-s+s^2\ell_1}.$$
  This equals $\Phi_{\rm R1}(\ell_1)-4s(1-s)\ell_1$, where $\Phi_{\rm R1}$ is the function $\Phi(y')$ of the rank-one attempt at $y'=(1+s)\ell_1$. The cube identity there gives $\Phi_{\rm R1}<1$, so $f<1$.
- **Both ends coincide ($\ell_1=1/(1+s)$):** the limit is $(2s\sigma/(1+s))^2<1$.

So $\Phi<1$ for all unit $u$, and Claims 5 and 1 give the certificate at every KKT point.

*From certificate to theorem.* A Gaussian minimiser exists, and it has KKT multipliers by Slater's condition (codex attempt). The certificate then gives operational sum rate $\ge\sup_Z\mathrm{WC}(Z)\ge f(B)$, which equals the BT minimum.

**Claim 7.** As in the rank-one attempt, apply Claim 6 to the code's per-terminal MMSE error covariances, then use continuity of the Gaussian value in the targets. For $d_2=1$, the trace and covariance constraints coincide at terminal 2. The continuity step is not written out, hence the label [sketch].

**Claim 8.** The rank-one sufficient condition is $\operatorname{dist}_{\rm op}(2C,\mathcal V)<1$. In the dual it reads: for all $\Gamma$ with $\|\Gamma\|_1\le1$,
$$\langle\Gamma,2C-c_1\rangle-\|M_1^{1/2}\Gamma M_2^{1/2}\|_1<1.$$
Here $2C-c_1=\sigma\big(M_1ef^\top+ef^\top M_2+s(\ell_1+\ell_2)ef^\top\big)$.

The objective is concave in $\Gamma$, so restricting to rank-one $\Gamma$ (which would reduce to a vector computation like Claim 6) is not justified a priori. Numerically the worst $\Gamma$ has $\sigma_2/\sigma_1\le0.034$, i.e. it is nearly rank one. In the samples, $\max\operatorname{dist}=0.9949$ for $(2,2)$, $0.9942$ for $(3,3)$ and $0.9947$ for $(3,2)$.

**Claim 9.** `code/fullcert_counterexample.py` embeds the data:
- $C=\operatorname{diag}(0.9931018653859428,\,0.5827512329969295)$;
- $L_1$ and $L_2$ of rank one (values in the script);
- $M_1$ and $M_2$ of rank one.

The realisation is built as follows:
- $B_k=b\,v_kv_k^\top$ with $v_k\in\ker M_k$;
- $\Sigma=(E^{-1}-B)^{-1}$;
- $D_k=E_{kk}+\tau w_kw_k^\top$ with $w_k\in\ker L_k$, which forces $L_k$ onto the given direction.

For $(b,\tau)=(0.3,0.3)$ the class is $\mathcal D_3$ and $f(B)=0.4516640503$ nats. The certificate SDP, taken over all $(L,M')$ satisfying the KKT and complementarity conditions, has $\min t=0.01468$, where $t$ is the absolute slack. With $\tau=0$ the extra multipliers restore feasibility ($t=-0.0017$).

Caveats:
- Global optimality is only numerical.
- The direct evaluation of $\sup_Z\mathrm{WC}(Z)$ was unreliable here. It returned values above $f(B)$, which is impossible, and Clarabel and SCS disagreed; this matches the referee's dead end. So I do **not** claim that the Wang–Chen bound has a gap. A supremum attained only as $Z$ degenerates is not excluded, because the closed certificate tests an attained limit and does not control blow-up of the multipliers.

**Claim 10.** See the Verification section and `code/fullcert_stress.out`.

## Verification

All checks are floating point unless stated otherwise. Lean was not run, per instructions; the problem has `lean_status: pending`.

- `code/fullcert_vs_verify.py 1 300 60` (output in `code/fullcert_vs_verify.out`) checks Claim 6.
  - **Part A, 300 abstract $d_2=1$ extreme or mixed KKT samples, $d_1=2..4$.** Of these, 195 have $M_1\ne0$ and $m_2>0$.
    - $\max\operatorname{dist}(2C,\mathcal V)=0.99970<1$.
    - The distance never exceeds the analytic bound of Step 1 (largest excess $9\times10^{-9}$).
    - The explicit certificate passes: $\min\operatorname{eig}G=1.5\times10^{-4}$, $\min\operatorname{eig}(ELE+M'-E+G)=1.3\times10^{-4}$, and $\operatorname{bd}(M')=M$ exactly.
  - **Parts B and C, end-to-end.** 25 random $\mathcal D_3$ instances and 59 targeted $\mathcal C{:}\mathcal D_3$ instances. Of the targeted ones, 21 have $B_2=0$, $B_1$ singular and the $D_2$ constraint active, so they are outside the rank-one theorem.
    - The certificate is built in original coordinates with $G=(1-\eta)G_0$, $\eta=10^{-3}$.
    - Results: $Z^{-1}\succ0$, $A+Z^{-1}$ exactly block diagonal, $\Lambda\succeq0.05I$, $W\succeq-8\times10^{-6}$, $|M'B|\le5\times10^{-4}$ (the multiplier tolerance), and $N'+G_0\succeq0.03I$.
- `code/fullcert_inequality.py` (output in `code/fullcert_inequality.out`) checks the steps of Claim 6.
  - Steps 2–3 on $1.7\times10^6$ random points: $A\le\sigma$; $\max(A_+^2+B_+^2)=0.999999995$, approached only as $s\to1$; and both derivative signs.
  - The identity $\Phi_{\rm R1}-f=4s(1-s)\ell$ in exact rational arithmetic.
  - The bound $\|c_1\|<1$. The bound $\|c_1\|\le2\sigma/(1+\sigma^2)$ also held numerically, but it is not claimed.
  - The cube identity itself was already checked exactly in `code/identity_check.py` and `referee_rank1.py` Part A.
- `code/fullcert_stress.py` (output in `code/fullcert_stress.out`) gives the numbers in Claims 8 and 10. Note that the block-diagonal certificate fails at most extreme points (for example 82 of 147 in $d=(2,2)$), while the full-$M'$ certificate almost never does.
- `code/fullcert_counterexample.py` (output in `code/fullcert_counterexample.out`) gives Claim 9. Both solvers agree on every infeasibility margin.
- I re-derived Claims 1–6 by hand. The numerics above test the written proof, not the code it came from. **No independent review yet.**

**Paper-worthiness (honest).**
- The vector–scalar sum-rate theorem is, as far as I found (see References), new. Rahman–Wagner (arXiv:1001.4739v1, §6) settle the two-distortion vector–scalar problem only when $D$ has no coupling ($b=0$), plus parts of the boundary.
- Together with the rank-one reduction and the evidence that the Wang–Chen certificate route fails in $d=2$, this is a reasonable **Note**: correctness about 5 pending review and formalisation, novelty about 3–4, significance about 3.
- A Full Paper would need Claim 8 proved, which would give all rank-one $\Sigma_{12}$, or a rigorous version of Claim 9.

## Dead ends

- **Explicit generalisations of the rank-one formula.** I tried $G_2\in\{S_2^{1/2}L_2S_2^{1/2},\ L_2^{1/2}S_2L_2^{1/2},\ \operatorname{sym}(S_2L_2),\ S_2\#L_2\}$ with $G_1=VG_2^{-1}V^\top$, in the one-sided full-rank case. All are infeasible, with margins down to $-0.58$ ($d=2$) and $-0.76$ ($d=3$). They push $I-G_2$ towards singularity in weakly correlated directions.
- **Rank-one reduction of the dual for full-rank $C$.** By Sion's theorem the certificate is equivalent to $\Xi\ge0$ for all PSD $\begin{pmatrix}P_1&\Lambda\\ \cdot&P_2\end{pmatrix}$ and $\begin{pmatrix}P_1&\Gamma\\ \cdot&P_2\end{pmatrix}$. Rank-one $P_k$ do not attain the minimum: the gap to the SDP value was up to $7\times10^{-3}$. A "scalar" inequality along vectors $x,y$ is therefore only necessary.
- **Lens or "2E" sufficiency for full-rank $C$.** The Gram threshold exceeded the lens threshold by up to $1.19$ (Claim 10). So Claim 5 has no full-rank analogue.
- **Adversarial search with an absolute margin.** The margin $t^*$ with $\pm tI$ slack saturates at about $-\lambda_{\min}(E)/2$, which is independent of $L$, so its gradient is zero. I replaced it by the scale-free $\kappa^*$.
- **Direct maximisation of $\mathrm{WC}(Z)$ over $Z$ (Claim 9 instance).** Nelder–Mead over $G$ with an inner convex solve gave impossible values (0.644 > $f(B)=0.452$), and SCS disagreed ($-1.23$). The conditioning was $\operatorname{cond}(Z)\sim10^6$. I abandoned this; it is the same failure as the referee's dead end.
- **"Every KKT point" form of the referee's conjecture.** This form is true for $d_2=1$ (Claim 6). For full-rank $C$ it fails even at a numerically global optimum (Claim 9), so the obstruction is not merely that spurious KKT points exist.

## References

- Prior attempts in this directory:
  - `2026-12-12-codex-new-r1-a.md`: lifting criterion, limiting argument, Slater.
  - `2026-12-12-claude-opus-5-5-rank-one-sumrate.md`: Claim 1 certificate, the cube identity and $\Phi$, the trace argument.
  - `2026-12-13-claude-opus-5-5-referee.md`: the full-$M'$ certificate (its Claim 2) and the conjecture tested here (its Claim 8).
- J. Wang and J. Chen, "Vector Gaussian two-terminal source coding," *IEEE Trans. Inf. Theory* 59(6):3693–3708, 2013. The definitions of $\mathcal D_0,\dots,\mathcal D_3$ and the statement that $\mathcal D_3$ is open are taken as quoted in the attempts above. I did not re-read it.
- J. Wang and J. Chen, "Vector Gaussian multiterminal source coding," *IEEE Trans. Inf. Theory* 60(9):5533–5552, 2014. Theorem 5, as used in the earlier attempts; not re-read.
- M. S. Rahman and A. B. Wagner, "Rate region of the Gaussian scalar-help-vector source-coding problem," arXiv:1001.4739v1 (26 Jan 2010). I read the arXiv v1 text, including the abstract and §6, "The General Source-Coding Problem." §6 gives an outer bound for the vector–scalar problem with distortion constraints on both sources. Lemma 6 shows it is tight when $b=0$ (no cross term in $D$ between the correlated scalar component and the rest), and only on parts of the boundary otherwise. The journal version (IEEE Trans. Inf. Theory 58(1), 2012, per a citing reference list seen in search results) was not read.
- C. Deng, S. Wu, Q. Zhang, "On the scalar-help-vector source coding problem," arXiv:1904.05179. I read the abstract and listing only. It is withdrawn and treats a different setup (a helper with $L$ scalar encoders), so it is not relied on.
- A. B. Wagner, S. Tavildar, P. Viswanath (IEEE T-IT 2008) and J. Wang, J. Chen, X. Wu (IEEE T-IT 2010): scalar background, seen through search results only.
- **Novelty searches (web).**
  - "Gaussian two-terminal source coding vector source and scalar source sum rate Berger-Tung optimal both distortion constraints".
  - "scalar-help-vector / vector-scalar Gaussian two-terminal source coding both distortion constraints sum rate Rahman Wagner follow-up".

  Neither found a result giving the vector–scalar sum rate for all $(D_1,D_2)$, nor the lens or distance reduction. I make no priority claim beyond these searches.
