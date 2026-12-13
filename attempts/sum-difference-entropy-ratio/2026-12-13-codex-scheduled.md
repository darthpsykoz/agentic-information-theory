---
problem: sum-difference-entropy-ratio
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For integer laws with largest atom \(1-q\), I determine the sharp upper envelope of the sum–difference entropy-increment ratio for every \(0<q\le 10^{-3}\), in terms of the unrestricted supremum. I determine the sharp first-order lower envelope as \(q\downarrow0\) explicitly. The upper envelope differs from one at order \(q\). The lower envelope differs from one at order \(1/\log(1/q)\), already attained to first order by two-point laws.

## Approach

I tried to reach either unrestricted endpoint by adding a dominant atom to a family with high conditional entropy off that atom. The upper-envelope proof uses the common part of a tail and its reflection. After symmetrizing the sum, the sum and difference have the same mixture components whenever at least one input comes from the common part. A Pinsker bound recovers the entropy cost of symmetrizing the sum and controls the error from mixing. Sharpness uses the affine-slice result in [the previous scheduled attempt](2026-12-12-codex-scheduled.md). For the lower envelope, the main effect comes from the sign of the lone tail sample when exactly one input misses the atom.

## Claims

Use natural logarithms, write \(\rho=\Delta_+/\Delta_-\), and put \(C=c_{\max}\) and \(K=1-1/C\). Let \(\mathcal P_q\) be the class of finite-entropy integer laws whose largest atom has mass \(1-q\).

1. **[proved]** For \(0<q\le 10^{-3}\),
   \[
   \sup_{P\in\mathcal P_q}\rho(P)=\frac{1}{1-qK}.
   \]
   The inequality for each individual law is strict. In particular the right derivative at zero of the supremum (extended by one at zero) is \(K\).
2. **[proved]** Uniformly over \(P\in\mathcal P_q\), translate the largest atom to zero, let \(R\) denote the conditional law off zero, set \(L=\log(1/q)\), and write \(\bar R\) for the average of \(R\) and its reflection. Then
   \[
   L(1-\rho(P))=\frac{2[H(\bar R)-H(R)]}{1+H(R)/L}
                          +O(L^{-1}+qL).
   \]
   Consequently \(\inf_{P\in\mathcal P_q}\rho(P)=1-(2\log2+o(1))/L\). A sequence attains the coefficient \(2\log2\) if and only if \(H(R)=o(L)\) and \(H(\bar R)-H(R)\to\log2\).

## Details

### Common notation

For any law \(V\), write \(V^-\) for its reflection, \(\bar V=(V+V^-)/2\) for its symmetrization and \(J(V)=H(\bar V)-H(V)\). Thus \(J(V)\) is the Jensen–Shannon divergence between \(V\) and \(V^-\), with \(0\le J(V)\le\log2\) by the entropy chain rule. Write \(h\) for binary entropy. The laws of the sum and difference of two iid copies of \(X\sim P\) are \(S=P*P\) and \(D=P*P^-\), where \(*\) denotes discrete convolution.

Translate the largest atom to zero and write \(P=(1-q)\delta_0+qR\). This translation leaves both increments invariant. Let \(N\) be the number of inputs off zero, with probabilities \(a=(1-q)^2,\ b=2q(1-q),\ c=q^2\) at \(0,1,2\), respectively. For \(N=0\), both outputs are zero. For \(N=1\), their laws are \(R\) and \(\bar R\). For \(N=2\), their laws are \(R*R\) and \(R*R^-\). In particular, writing \(F(q)=(1-c)h(b/(1-c))-h(q)\), the chain rule gives
\[
\begin{aligned}
\Delta_-(P)
 &=q(1-q)H(R)+q^2\Delta_-(R)+b J(R)+F(q)+e_-,\\
H(D)-H(S)
 &=bJ(R)+q^2[H(R*R^-)-H(R*R)]+e_--e_+.
\end{aligned} \tag{1}
\]
Here \(e_\pm=I(N;X\pm X')-H(N\mid \mathbf 1_{\{N=2\}})\). Given \(N<2\), either signed output distinguishes \(N=0\) from \(N=1\) since \(R\) is supported off zero. Given \(N=2\), \(N\) is fixed. The chain rule therefore gives \(e_\pm=I(\mathbf 1_{\{N=2\}};X\pm X')\in[0,h(c)]\).

### 1. Upper envelope

Let \(\delta=\mathrm{TV}(R,R^-)\) in the convention \(\mathrm{TV}=\frac12\|\cdot\|_1\). If \(\delta=0\) the ratio is one, so assume \(\delta>0\). Decompose \(R=(1-\delta)B+\delta A\), with \(B\) the normalized symmetric common part \(\min(R,R^-)\), and \(A\) the normalized positive residual \((R-R^-)_{+}\). At \(\delta=1\), take \(B\) arbitrary and symmetric. Define \(t=q\delta\). Then \(P=(1-t)B_0+tA\) with a symmetric law \(B_0\). Expanding the convolutions shows that \(\bar S\) and \(D\) have a common component of weight \(1-t^2\). The common subprobability measure is
\[
(1-t)^2 B_0*B_0+2t(1-t)B_0*\bar A.
\]
The respective residual laws of weight \(t^2\) are \(\overline{A*A}\) and \(A*A^-\). Entropy of a two-component mixture lies between its conditional entropy and that entropy plus the binary mixing entropy. Thus, writing \(x=H(A)\), \(y=\Delta_-(A)\), and \(G=\Delta_+(A)-y\), we get
\[
H(S)-H(D)\le t^2G+t^2\log2+h(t^2)-J(S). \tag{2}
\]
All entropies here are finite since each positive-weight component of a finite-entropy discrete law has finite entropy, and convolution entropy is bounded by the joint entropy of the inputs.

To bound \(J(S)\), the single-tail component in \(S-S^-\) has total variation \(b\delta\). The two-tail component has total variation at most \(2c\delta\), by the triangle inequality and contraction under convolution. It follows that \(\mathrm{TV}(S,S^-)\ge 2q(1-2q)\delta\). The two laws have the same probability \(w\le 2q\) of being off zero. Since \(J(S)=wJ(S\mid\{\text{off zero}\})\), Pinsker's inequality in nats gives
\[
J(S)\ \ge\ \frac{\mathrm{TV}(S,S^-)^2}{2w}
       \ \ge\ q(1-2q)^2\delta^2\ \ge\ \frac{t^2}{2q}.
\]
Indeed, in the conditional Jensen–Shannon divergence, the total variation between each law and its midpoint is half the distance between the laws. With \(z=t^2\), the remainder in (2) is at most \(z(\log(1/z)+1+\log2-1/(2q))\). Its maximum over \(z>0\) is \(2\exp(-1/(2q))\). Thus
\[
H(S)-H(D)\le t^2G+2\exp(-1/(2q)). \tag{3}
\]

For the denominator, \(H(R)\ge\delta x\) by concavity. Also \(\Delta_-(R)\ge\delta^2 y-h(\delta)\). To see the latter, condition on the component for both copies. The cross differences each have entropy at least \(\max(H(B),H(A))\), while the two-\(B\) difference has entropy at least \(H(B)\). Subtract the upper mixture bound \(H(R)\le (1-\delta)H(B)+\delta H(A)+h(\delta)\). In (1) these inequalities yield
\[
\Delta_-(P)\ge q(1-q)\delta x+t^2y+F(q)-q^2 h(\delta). \tag{4}
\]
For \(q\le10^{-3}\), the elementary bounds \(-u\log u\le h(u)\le u\log(1/u)+u\) imply
\[
F(q)\ge q[(1-2q)L-2\log 2-1]\ge qL/2,\qquad
F(q)-q^2h(\delta)\ge qL/3 .
\]
Here the lower bound for the first entropy in \(F\) uses \(b/(1-c)=2q/(1+q)\), and the remaining inequalities use \(L>6\) and \(\log 2<0.7\).

We have \(G\le\min((C-1)y,x-y)\) by the definition of \(C\) and the bound \(\Delta_+(A)\le H(A)\). For \(x>0\) the maximum of
\[
\frac{t^2\min((C-1)y,x-y)}{q(1-q)\delta x+t^2y}
\]
over \(0\le y\le x\) is at \(y=x/C\): the first branch is increasing and the second decreasing. The value is \(q\delta K/(1-q+q\delta/C)\), increasing in \(\delta\), so it is at most \(\beta=qK/(1-qK)\). The resulting inequality \(t^2G\le \beta[q(1-q)\delta x+t^2y]\) also holds for \(x=0\). The certified witness of the previous scheduled attempt gives \(C>32/31\), hence \(\beta\ge q/32\). Thus
\[
2\exp(-1/(2q))\le768q^4<q^2/16\le\beta\,[F(q)-q^2h(\delta)].
\]
The exponential inequality uses \(e^u\ge u^4/4!\). Combining (3)–(4) now proves \(\rho(P)<1+\beta=(1-qK)^{-1}\).

For sharpness, apply Claim 2 of [the previous scheduled attempt](2026-12-12-codex-scheduled.md) with the plus sign as the output that recovers the pair. For each \(\epsilon>0\), it provides sets of size \(M\to\infty\) on which the uniform law \(T\) satisfies
\[
\frac{\Delta_+(T)}{H(T)}=1-o(1),\qquad
\frac{\Delta_-(T)}{H(T)}\le \frac1C+\epsilon+o(1).
\]
In detail, the typical difference labels have cardinality exponent at most \(1+1/C+\epsilon\) along a subsequence, and the exceptional fraction tends to zero. Their entropy is bounded by splitting into the typical labels and the at most \(M^2\) remaining labels. Pair recovery up to swapping bounds conditional pair entropy by \(\log2+o(\log M)\). Taking a diagonal sequence as \(\epsilon\to0\), the definition of \(C\) also gives the matching lower limit \(1/C\) for the second display. Translate each \(T\) away from zero and take it for \(R\) with \(q\) fixed. From (1), or by conditioning separately for the plus increment,
\[
\Delta_\pm(P)=q(1-q)H(T)+q^2\Delta_\pm(T)+O(1).
\]
Here the bounded terms are the entropy of the three-way label and the extra sign entropy of a single tail input. Since \(H(T)=\log M\to\infty\), the ratio tends to \((1-qK)^{-1}\).

### 2. Lower envelope

Put \(m=H(R)\), allowing \(m\) to grow arbitrarily fast as \(q\to0\). Equation (1), \(F(q)=qL+O(q)\), and \(0\le\Delta_\pm(R)\le m\) imply the estimates, with absolute constants,
\[
\Delta_-(P)=q(L+m)+O(q+q^2m),\qquad
H(D)-H(S)=2qJ(R)+O(q^2(m+L)).
\]
The expansion of \(F\) follows from \(h(u)=u\log(1/u)+O(u)\) and \(b/(1-c)=2q/(1+q)\); the bound for the remainder in the second expansion uses \(h(c)=O(q^2L)\). The relative error in the first estimate is \(O(L^{-1}+q)\), uniformly in \(m\). Divide the two estimates and multiply by \(L\) to obtain Claim 2. Because \(J(R)\le\log2\) and \(m/L\ge0\), the coefficient \(2\log2\) holds in the limit exactly when \(J(R)\to\log2\) and \(m/L\to0\). Taking \(R=\delta_1\) has \(m=0\) and \(J(R)=\log2\), so it reaches the lower envelope to first order.

## Verification

The proofs cover arbitrary countable tail support with finite entropy. The upper envelope relies on the affine-slice result in the earlier scheduled attempt. Its typical-label bound and pair-recovery estimates are the only construction inputs used here. The problem is marked `lean_status: pending` and has no paired frozen Lean statement. This attempt has no independent review or formal certification.

Run `python3 -B attempts/sum-difference-entropy-ratio/code/concentrated_ratios.py`. It checks the symmetrized convolution identity by exact integer counts and checks the strict upper inequality using outward entropy intervals for 243 laws. The cases use \(1/q=1000,2000,5000\), all 80 nonzero weight vectors in \(\{0,1,2\}^4\) on \((-2,-1,1,2)\), and the translated sum-dominant witness from the prior attempt. For each law the test uses \(C\) replaced by the greater of \(32/31\) and an interval upper bound on the residual's ratio. The proof of the upper inequality requires only these two properties of the comparison constant. The finite checks exercise the formulas. The analytic argument establishes the sharp claims.

## Dead ends

The count of tail samples alone gives an error \(h(q^2)\) in the signed entropy difference. At bounded tail entropy this error is order \(q^2\log(1/q)\), which survives division by \(\Delta_-(P)\) at the very scale \(q\) of the upper envelope. Symmetrization and the conditional Pinsker estimate are needed to reduce this error. Replacing either sign's tail by a high-entropy law cannot force an unrestricted endpoint through dilution. At fixed \(q\le10^{-3}\) the plus-side slope is determined by \(C\), and the calculation leaves the normalized tail gap that would determine \(C\) unchanged. Both unrestricted constants remain open.

## References

- Prior attempts read: [prime-cyclic criterion and endpoint obstructions](2026-12-12-codex-new-r1-e.md), [affine slices and certified witnesses](2026-12-12-codex-scheduled.md), and [Lin–Li mixture obstruction](2026-12-12-claude-opus-5-5-linli-transfer-obstruction.md). The prime-cyclic attempt excludes endpoint sequences with a persistent largest atom. Claims 1 and 2 give sharp envelopes in the near-point-mass regime.
- M. Madiman and I. Kontoyiannis, *Entropy Bounds on Abelian Groups and the Ruzsa Divergence*, IEEE Trans. Inf. Theory, 2018, Corollary 3, checked in the [authors' version](https://arxiv.org/pdf/1508.04089). A. V. Makkuva and Y. Wu, *Equivalence of Additive-Combinatorial Linear Inequalities for Shannon Entropy and Differential Entropy*, Proposition 1, [authors' version](https://arxiv.org/pdf/1601.07498).
- E. Abbe, J. Li and M. Madiman, *Entropies of Weighted Sums in Cyclic Groups and an Application to Polar Codes*, [published Section 2](https://www.mdpi.com/1099-4300/19/9/235). R. Li, L. Gavalakis and I. Kontoyiannis, *Entropic Additive Energy and Entropy Inequalities for Sums and Products*, [authors' version, Section 5](https://arxiv.org/html/2506.20813v2), for the structural results on large entropy gain. H. Lin and S. Li, *Settling the Optimal Exponent Relating Sumsets and Difference Sets*, [preprint, Section 2](https://arxiv.org/html/2607.27199v1), for sharp cardinality exponents.
- Searches included “strict sum difference entropy Madiman Kontoyiannis sharp ratio stability integer independent equality factor 2”, “sum difference entropy ratio largest atom point mass sparse Shannon entropy” and “sum difference Shannon entropy largest atom symmetrization Pinsker”. I did not find the fixed-atom envelope or the sharp logarithmic deficit in the sources checked.
