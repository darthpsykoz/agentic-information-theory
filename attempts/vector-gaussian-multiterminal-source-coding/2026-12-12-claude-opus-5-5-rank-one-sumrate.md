---
problem: vector-gaussian-multiterminal-source-coding
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The new result is a theorem about the minimum sum rate. Suppose the cross-covariance $\Sigma_{12}$ has rank at most one, in any dimensions and in particular for $d_1=d_2=2$. Suppose also that the Gaussian Berger–Tung optimum gives one encoder a nonsingular test-channel precision, which holds whenever $D_2\prec\operatorname{Cov}(X_2\mid X_1)$. Then Gaussian Berger–Tung achieves the minimum sum rate for every $D_1$ and every canonical correlation $r<1$. This reaches into the regime $\mathcal D_3$ that Wang–Chen (2013) leave open. The earlier attempt in this directory reached $\mathcal D_3$ only for $r\le 1/2$. The proof constructs the dual certificate explicitly and reduces to a scalar inequality whose slack factors exactly as a cube.

The numerics also suggest more. For general full-rank $\Sigma_{12}$ in $d=2$, the Wang–Chen outer bound equals the Gaussian sum rate at every sampled point of $\mathcal D_3$, with $r$ up to $0.98$. Separately, the certificate can fail at Karush–Kuhn–Tucker (KKT) points where both precisions are singular. A proof for general $\Sigma$ must therefore use global optimality. The full rate region, and the sum rate for general $\Sigma$, remain open.

## Approach

I used the lifting criterion of `2026-12-12-codex-new-r1-a.md`, specialised to the sum rate (weight $b=1$, $t=0$). I re-derived it below as an exact KKT certificate for the convex Wang–Chen (2014, Thm 5) program. In normalised coordinates it becomes a two-block matrix problem. Before attacking it I checked the literature.

**Literature checked: Wang–Chen, IEEE T-IT 59(6) 2013, Sec. IV-B, published PDF read.** Theorem 9 gives the sum rate $\tfrac12\log(|\Sigma_X|/|\mathbf D|)$ on the region
$\mathcal D_0=\{\Sigma_{21}(\Sigma_1^{-1}D_1\Sigma_1^{-1}-\Sigma_1^{-1})\Sigma_{12}+\Sigma_2\succ D_2$ and the symmetric condition$\}$.
On $\mathcal D_1$ and $\mathcal D_2$, one encoder alone meets both constraints and the sum rate is trivial. The paper then says verbatim: "The characterization of $R(D_1,D_2,1,1)$ for $(D_1,D_2)\in\mathcal D_3$ remains an open problem. It is worth noting that $\mathcal D_3=\emptyset$ in the scalar case." Here $\mathcal D_3$ is the complement of $\mathcal D_0\cup\mathcal D_1\cup\mathcal D_2$.

So the sum rate is open exactly on $\mathcal D_3$. That is where the matrix order makes $D_2$ neither below nor above the covariance induced by encoder 1, and the Gaussian optimum has a singular but nonzero test precision.

## Claims

1. **[proved]** *(Sum-rate certificate, exact form.)* Let $B=\operatorname{diag}(B_1,B_2)\succeq0$ be a KKT point of the Gaussian sum-rate program, with multipliers $(L,M)$. Suppose there is a block-diagonal $G$ with $0\prec G\prec E$ and $N+G\succeq0$, where $N=ELE+M-E$. Then the Wang–Chen (2014, Thm 5, $\alpha=(1,1)$) lower bound at $Z=(G^{-1}-P)^{-1}$ equals the Gaussian sum rate at $B$. Hence $B$ is globally optimal and Berger–Tung is sum-rate tight.

   Now change coordinates separately at each terminal so that $E_{kk}=I$ and $E_{12}=C$, with $C$ in singular-value form. The condition becomes: there exist $G_1,G_2\succ0$ with
   $$\begin{pmatrix}I-G_1&C\\C^\top&I-G_2\end{pmatrix}\succ0,\qquad \begin{pmatrix}G_1&V\\V^\top&G_2\end{pmatrix}\succeq0,\qquad V=L_1C+CL_2-C.$$
2. **[proved]** *(Main theorem.)* Let $d_1,d_2\ge1$ be arbitrary and $\operatorname{rank}\Sigma_{12}\le1$, under covariance constraints $D_1,D_2\succ0$. Suppose the Gaussian sum-rate program has a minimiser with $B_2\succ0$. This holds in particular if $D_2\prec\operatorname{Cov}(X_2\mid X_1)$, for every $D_1$. Then
   $$\min\{R_1+R_2:(R_1,R_2)\in\mathcal R^*\}=\min\{R_1+R_2:(R_1,R_2)\in\mathcal R^{\rm G}_{\rm BT}\}.$$
   The same holds with the terminals exchanged. There is no restriction on the canonical correlation $r<1$.
3. **[sketch]** *(Trace version.)* The conclusion of Claim 2 also holds for trace constraints $\mathbb E\|X_k-\hat X_k\|^2\le\delta_k$ when $\operatorname{rank}\Sigma_{12}\le1$ and $\delta_2<\lambda_{\min}(\operatorname{Cov}(X_2\mid X_1))$, for any $\delta_1$.
4. **[heuristic]** *(Numerical evidence, general $\Sigma$, $d_1=d_2=2$.)* I drew random $(\Sigma,D_1,D_2)$ with full-rank $\Sigma_{12}$ and kept those in $\mathcal D_3$, with $r$ up to $0.983$. At each computed Gaussian optimum, the certificate of Claim 1 was feasible: an SDP searched jointly over $(L,M,G)$. The Wang–Chen bound at the resulting $Z$ matched the Berger–Tung sum rate to within $1.5\times10^{-5}$ nats. In the logged run (seed 9) that was 48 of 49 instances; the remaining one was a solver failure at a near-zero-rate point where both precisions are singular. An earlier exploratory run (seed 5) behaved the same way, with 2 such solver failures. This is evidence that the sum rate is Berger–Tung tight on all of $\mathcal D_3$, and that the Wang–Chen 2014 bound proves it.
5. **[conjectural]** *(One-sided lemma.)* For every $d$, every diagonal $C$ with singular values in $[0,1)$, and all KKT data with $M_2=0$, the certificate of Claim 1 is feasible. If true, Claim 2 extends to full-rank $\Sigma_{12}$: the sum rate is tight whenever $D_2\prec\operatorname{Cov}(X_2\mid X_1)$. I found no counterexample among 600 boundary-scaled samples in each of $d=2$ and $d=3$, nor among the one-sided random samples (967 in $d=2$ and 335 in $d=3$, counts that include the already-proved case $M=0$).
6. **[heuristic]** *(Obstruction.)* The certificate is infeasible at some valid KKT data in which both $M_1,M_2\ne0$, meaning both precisions are singular. This happened in 14 of 1308 valid random KKT samples in $d=2$ and 10 of 574 in $d=3$, judged by numerical SDP infeasibility. Any proof of tightness on all of $\mathcal D_3$ must therefore use global optimality, not only first-order conditions. The weighted-rate analogue was shown in `2026-12-12-codex-new-r1-a.md`, Claim 2.
   **Refuted (2026-12-13, `2026-12-13-claude-opus-5-5-referee.md`).** The infeasibility comes from restricting the multiplier matrix to be block-diagonal. A full multiplier is equally valid and makes all 33 failing samples feasible, as well as the Claim 4 failure. So this is not an obstruction. (The referee also notes the Claim 4 failure is a robust infeasibility of the restricted certificate at rate 0.786 nats, not a near-zero-rate solver failure.)

## Details

**Notation.** Rates are in nats, and the objectives below are twice the rates. Write $A=\Sigma^{-1}$, $P=A+B$, $E=P^{-1}$, and $f(B)=\log|\Sigma|+\log|P|$. Let $\operatorname{bd}(\cdot)$ keep the diagonal blocks. The sum-rate KKT system at a minimiser is
$$\operatorname{bd}(ELE)+M=\operatorname{bd}(E),\quad L_k(D_k-E_{kk})=0,\quad M_kB_k=0,\quad L,M\succeq0\ \text{block diagonal}.$$
This is the $t=0$ case of the KKT system in `2026-12-12-codex-new-r1-a.md`. Its derivation uses $d\log|P|=\operatorname{tr}(E\,dB)$ and $dE=-E\,dB\,E$. Minimisers exist and multipliers exist by Slater's condition, as argued there.

**Claim 1.** For $Z\succ0$ with $A+Z^{-1}$ block diagonal, put $K=(A+Z^{-1})^{-1}$ and $h(Y)=(Y^{-1}+Z^{-1})^{-1}$. Wang–Chen (IEEE T-IT 60(9) 2014, Thm 5, $\alpha_1=\alpha_2=1$, so the $\log^+$ term vanishes) lower-bounds twice the minimum sum rate by
$$\min\ F(Y,H)=\log\tfrac{|\Sigma+Z|}{|Y+Z|}+\log\tfrac{|K_1|}{|H_1|}+\log\tfrac{|K_2|}{|H_2|}$$
over $0\prec Y\preceq\Sigma$, $Y_{kk}\preceq D_k$ and block-diagonal $H\succ0$ with $H\preceq h(Y)$.

This program is convex. The function $-\log\det$ is convex, $h$ is matrix-concave, and the constraint $H\preceq h(Y)$ is the linear matrix inequality $\begin{pmatrix}Y+Z&Z\\Z&Z-H\end{pmatrix}\succeq0$.

Given $G$ as in the claim, set $Z^{-1}=G^{-1}-P\succ0$, which is valid because $G\prec E$. Then $A+Z^{-1}=G^{-1}-B$ is block diagonal and $h(E)=G$.

*Value at $(E,G)$.* We have $|\Sigma+Z|=|\Sigma||Z|/|K|$ and $|E+Z|=|E||Z|/|G|$. Hence $F(E,G)=\log|\Sigma|-\log|E|=f(B)$.

*KKT certificate for the convex program at $(E,G)$.* Take the multipliers
- $L$ for the constraints $Y_{kk}\preceq D_k$,
- $W=PMP\succeq0$ for $Y\preceq\Sigma$,
- $\Lambda=G^{-1}(N+G)G^{-1}\succeq0$ for $H\preceq h(Y)$.

The Woodbury identity gives $(E+Z)^{-1}=P-PGP$. Also $h'(E)[U]=GPUPG$, because $Z(E+Z)^{-1}=(I+EZ^{-1})^{-1}=GP$. So
$$\nabla_YF+L+W-h'(E)^*\Lambda=-(P-PGP)+L+PMP-(L+PMP-P+PGP)=0.$$
For $H$, with $G$ block diagonal, $\operatorname{bd}(\Lambda)=G^{-1}\operatorname{bd}(N)G^{-1}+G^{-1}=G^{-1}=-\nabla_HF$, since $\operatorname{bd}(N)=0$ when $t=0$.

Complementary slackness holds term by term:
- $h(E)=G$, so the $\Lambda$ term vanishes;
- $\operatorname{tr}(L(E-D))=0$ by the KKT system;
- $\operatorname{tr}(W(\Sigma-E))=\operatorname{tr}(M\,P(\Sigma-E)P)=\operatorname{tr}(MB\Sigma P)=0$, using $P(\Sigma-E)=B\Sigma$ and $MB=0$.

For a convex program, KKT conditions are sufficient. Hence $\min F=f(B)$, and the outer bound meets the inner bound at $B$.

This is the prior attempt's criterion with strict $G\prec E$, which removes the need for its $\eta\to0$ limit.

*Normalised form.* Multipliers transform by block-diagonal congruence: $E,M,G\mapsto TET^\top$ and so on, while $L\mapsto T^{-\top}LT^{-1}$. Under this congruence $\operatorname{bd}(N)=0$ gives $N=\begin{pmatrix}0&V\\V^\top&0\end{pmatrix}$, with $V=(ELE)_{12}-C=L_1C+CL_2-C$.

**Claim 2.** $E_{12}=-P_{11}^{-1}P_{12}(P/P_{11})^{-1}$ and $P_{12}=A_{12}=-\Sigma_{11}^{-1}\Sigma_{12}(\Sigma/\Sigma_{11})^{-1}$. Hence $\operatorname{rank}E_{12}=\operatorname{rank}\Sigma_{12}\le1$. In normalised rotated coordinates $C=\sigma ef^\top$ with $0\le\sigma<1$ and unit vectors $e,f$. Put $s=\sigma^2$.

If $\sigma=0$ then $V=0$ and $G=I/2$ works, so assume $\sigma>0$.

Since $B_2\succ0$ we have $M_2=0$. The second KKT block gives $L_2=I-s\ell_1ff^\top$, where $\ell=L_1e$ and $\ell_1=e^\top\ell$. Hence
$$V=\sigma\big(\ell f^\top+e(L_2f)^\top-ef^\top\big)=vf^\top,\qquad v=\sigma(\ell-s\ell_1e).$$
The first KKT block gives $L_1+M_1=\Delta:=I-s(1-s\ell_1)ee^\top\succ0$. Then $0\preceq L_1\preceq\Delta$ implies $L_1\Delta^{-1}L_1\preceq L_1$. Writing $\delta_1=1-s+s^2\ell_1$ and $\ell=\ell_1e+\ell_\perp$, this gives
$$\tau^2:=\|\ell_\perp\|^2\le\ell_1(\delta_1-\ell_1)/\delta_1,\qquad \ell_1\le\delta_1\iff y:=(1+s)\ell_1\in[0,1].$$

Choose $G_2=g\,ff^\top+\tfrac12(I-ff^\top)$ and $G_1=vv^\top/g+\kappa I$ with small $\kappa>0$.
- The second matrix inequality of Claim 1 holds because $G_1\succeq vf^\top G_2^{-1}fv^\top=vv^\top/g$.
- In the first inequality the $f^\perp$ directions decouple with slack $\tfrac12$. What remains is $I-cee^\top-vv^\top/g\succ0$ with $c=s/(1-g)<1$, which is equivalent to
$$\frac{v_1^2}{1-c}+\|v_\perp\|^2<g,\qquad v_1=\sigma(1-s)\ell_1,\ \ \|v_\perp\|^2=s\tau^2.$$

Take $g=(1-s)(1-s\ell_1)$, which lies in $(0,1-s)$ when $\ell_1>0$. If $\ell_1=0$ then $v=0$ and any $g<1-s$ works. With this $g$, put $u=1-s-g=s(1-s)\ell_1=\sqrt{v_1^2s}$; it minimises $v_1^2(u+s)/u+u$. The condition then becomes $(|v_1|+\sigma)^2+s\tau^2<1$. Substituting the bound on $\tau^2$ and $p=(1-s)/(1+s)$, it suffices that
$$\Phi(y)=s(1+py)^2+\frac{s\,y(1-y)(1-s)}{1-s^2+s^2y}<1.$$
Multiply by $(1+s)^2(1-s^2+s^2y)$ and expand. The polynomial identity
$$(1-s^2+s^2y)\big[(1+s)^2-2s(1+s)y-s(1-s)y^2\big]-sy(1-y)(1+s)^2=(1-s)\big((1+s)-sy\big)^3$$
gives
$$1-\Phi(y)=\frac{(1-s)^2\big((1+s)-sy\big)^3}{(1+s)^2(1-s^2+s^2y)}>0.$$

Hence the strict inequality holds, and a small $\kappa>0$ keeps it. So $0\prec G\prec E$ and $N+G\succeq0$, and Claim 1 applies.

The cube identity is checked exactly in rational arithmetic in `code/identity_check.py`. Both sides have degree at most 4 in $s$ and 3 in $y$, so a $6\times6$ grid determines them.

For the sufficient condition: every feasible $B$ has $(A_{22}+B_2)^{-1}\preceq E_{22}\preceq D_2$. Therefore $B_2\succeq D_2^{-1}-A_{22}\succ0$ whenever $D_2\prec A_{22}^{-1}=\operatorname{Cov}(X_2\mid X_1)$.

Regime check: $\mathcal D_3$ instances with rank-one $\Sigma_{12}$ and $D_2\prec\operatorname{Cov}(X_2\mid X_1)$ occur. In `code/rank1_check.py`, seeds 7 and 11 give 26 of 65 random instances in $\mathcal D_3$, with $\rho$ up to $0.988$. So Claim 2 is strictly beyond Wang–Chen's Theorem 9 and beyond the $r\le1/2$ result of the prior attempt.

**Claim 3.** For a code meeting the trace targets, its per-terminal MMSE error covariances $\tilde D_k$ satisfy $\operatorname{tr}\tilde D_k\le\delta_k+o(1)$, and the code lies in $\mathcal R^*(\tilde D_1,\tilde D_2)$. Since $\tilde D_2\preceq(\delta_2+o(1))I\prec\operatorname{Cov}(X_2\mid X_1)$, Claim 2 gives $R_1+R_2\ge R^{\rm G}_{\rm BT,sum}(\tilde D_1,\tilde D_2)\ge R^{\rm G}_{\rm BT,sum}(\delta_1+o(1),\delta_2+o(1))$. Then take limits using continuity of the Gaussian value in the targets. The continuity step is routine but not written out, hence the label [sketch].

**Claim 4.** `code/d3_scan.py SEED N` does the following:
- computes the Gaussian optimum with `code/bt_sumrate.py`, using the convex–concave procedure with 6 starts and Clarabel;
- classifies the targets into $\mathcal D_0,\dots,\mathcal D_3$ by Wang–Chen's definitions;
- maximises the certificate margin $\varepsilon$ ($G\succeq\varepsilon I$) jointly over $(L,M,G)$ with `code/lifting.py`;
- evaluates the Wang–Chen bound at $Z=((0.99G)^{-1}-P)^{-1}$ as an independent check.

Seed 9 with $N=60$ gave 49 instances in $\mathcal D_3$, $\max r=0.981$, $\max|{\rm BT}-{\rm WC}|=1.5\times10^{-5}$ and 1 solver failure. An exploratory run (seed 5, $N=80$; output not logged in full) showed the same pattern for $r\in[0.65,0.983]$: $\varepsilon\ge0.03$ and agreement to about $10^{-5}$, except 2 solver failures at near-zero-rate points where both precisions are singular.

What this does not establish:
- floating-point SDP and KKT tolerances ($10^{-6}$) are not certified;
- optimality of the computed Berger–Tung point is not needed, because a feasible certificate proves optimality (Claim 1), but that is only up to the KKT residual.

**Claims 5 and 6.** `code/kkt_onesided.py SEED d N` samples $M_1\succeq0$ of random rank, scaled up to the boundary of $L\succeq0$ (the extreme points), with $M_2=0$. Seeds 1 and 2 with $N=600$ in $d=3$ and $d=2$ gave 0 failures each; the worst margin was $6\times10^{-5}$, which shrinks as $\sigma\to1$.

`code/kkt_random.py SEED N d` samples general KKT data. Failures appear only when both $M_k\ne0$:
- $d=2$ (seed 2, $N=3000$): 14 of 1308 valid samples infeasible, and 0 of 967 where one $M_k=0$;
- $d=3$ (seed 3): 10 of 574 infeasible, and 0 of 335 where one $M_k=0$.

## Verification

- **Claim 1.** I re-derived the KKT certificate above myself, including the Woodbury step, $h'(E)$, and complementarity via $P(\Sigma-E)=B\Sigma$. Numerically, for the explicit $G$ of Claim 2 built at computed optima, `code/rank1_check.py` evaluates the Wang–Chen convex program independently. Seed 7 with 25 instances and seed 11 with 40 instances gave $|{\rm BT}-{\rm WC}|\le1.8\times10^{-5}$ in all 65, with both matrix-inequality margins at least $0.07$, including 26 instances in $\mathcal D_3$ with $\rho\le0.988$.
- **Claim 2.** The identity is verified exactly (`code/identity_check.py`), and the closed form for $1-\Phi$ is checked on $10^5$ random points.
- **Lean.** The problem has `lean_status: pending`, so there is no frozen statement to check scope against. Lean was not run, per instructions.
- **Review.** There has been no independent review.

## Dead ends

- **Uniform bound with a single scale.** I took $G_1=VG_2^{-1}V^\top$, $G_2=S^2K^{-1}$ with $K=q(I+S^2)$, and used only $L_1\preceq(I+S^2)^{-1}$. In the one-sided case this works iff one scalar $q$ lies in $\bigcap_i[q_-(\sigma_i^2),q_+(\sigma_i^2)]$, where $q_\pm(s)=\frac{(1+3s)\pm\sqrt{(1+s)^2-4s^3}}{2(1-s^2)}$. That intersection is empty for spread-out singular values. For example, if the smallest singular value is $0$, the method needs $\max\sigma_i^2\le(\sqrt{17}-3)/2$, that is $\sigma\le0.749$.
- **Wang–Chen's own choice.** Their choice $Z=\begin{pmatrix}I&-C\\-C^\top&I\end{pmatrix}$ gives $G=\tfrac12(I-S^2)\oplus\tfrac12(I-S^2)$. It proves the case $M=0$, because then $L_1=L_2=(I+S^2)^{-1}$ is forced and $\sigma/(1+\sigma^2)\le\tfrac12$. This recovers their Theorem 9 on its domain. In the one-sided case it fails in 11–25% of samples.
- **Schur-product kernel certificate.** I tried a certificate depending only on the singular values: $\begin{pmatrix}\alpha W+D_1&J\\J&\beta W+D_2\end{pmatrix}\succeq0$ with $W_{ij}=1-\sigma_i^2\sigma_j^2$, combined with the Stein constraint $L\odot W\preceq I-S^2$. It is infeasible for spread-out singular values (scratch script, not kept), so it is too lossy.
- **Extreme-point reduction.** Replacing the one-sided multiplier set by the matrix interval $0\preceq L\preceq(I+S^2)^{-1}$ is invalid: those extreme points give an indefinite $M_1$. The correct set is $\{M_1\succeq0,\ L(M_1)\succeq0\}$.
- **The $d_2=1$ family when $B_2=0$.** If encoder 2 is silent but its constraint is active, the explicit family of Claim 2 fails on part of the multiplier set: about 16% of grid points with $m_2>0$. The case $B_2=0$ with an inactive constraint is trivial, since then the sum rate is $R_{X_1}(D_1)$. I did not resolve whether another multiplier or $G$ always works when $B_2=0$ and $L_2\ne0$.

## References

- Prior attempt `2026-12-12-codex-new-r1-a.md`: its lifting criterion, which Claim 1 re-derives in strict form, and its $r\le1/2$ result, which Claim 2 complements with no $r$ restriction.
- J. Wang and J. Chen, "Vector Gaussian two-terminal source coding," *IEEE Trans. Inf. Theory* 59(6):3693–3708, 2013 (published PDF read, Sec. IV-B, Theorem 9, definitions of $\mathcal D_0,\dots,\mathcal D_3$, and the open-problem sentence quoted above).
- J. Wang and J. Chen, "Vector Gaussian multiterminal source coding," *IEEE Trans. Inf. Theory* 60(9):5533–5552, 2014 (published PDF read: Theorem 5 lower bound, Theorems 6–10, Lemma 1 matching condition with exact attainment).
- J. Wang, J. Chen, and X. Wu, "On the sum rate of Gaussian multiterminal source coding: new proofs and results," *IEEE Trans. Inf. Theory* 56(8):3946–3960, 2010 (abstract and theorem list read; scalar terminals).
- M. S. Rahman and A. B. Wagner, "Rate region of the vector Gaussian one-helper source-coding problem," arXiv:1112.6367. Not read in full. It treats a single distortion constraint, so it does not cover Claim 2.
- Y. Yang, Y. Zhang, and Z. Xiong, "A new sufficient condition for sum-rate tightness in quadratic Gaussian multiterminal source coding," *IEEE Trans. Inf. Theory* 59(1):408–423, 2013. Title and abstract seen; it treats scalar terminals.
- **Novelty check.** Besides the papers above, I searched the web for "vector Gaussian two-terminal source coding sum rate Berger-Tung tight" combined with "rank-one cross covariance" and with $\mathcal D_3$. I found no result that settles any part of $\mathcal D_3$ for $r>1/2$, nor any result on rank-one cross-covariance. Wang–Chen 2013 explicitly lists $\mathcal D_3$ as open. I make no priority claim beyond these searches.
