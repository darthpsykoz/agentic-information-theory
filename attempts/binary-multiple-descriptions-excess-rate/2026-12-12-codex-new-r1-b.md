---
problem: binary-multiple-descriptions-excess-rate
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

At excess sum rate $\sigma=2R-1$, the operational side-distortion gain is between order $\sqrt{\sigma}$ and order $\sqrt{\sigma\ln(1/\sigma)}$. This determines its logarithmic exponent and improves the earlier quartic excess-rate converse to quadratic up to a logarithm. The exact curve and binary Zhang–Berger (ZB) optimality remain open.

## Approach

I tried to tensorize the one-letter ZB optimum. The dependence relaxation of the December 8 general-problem attempt is actually exact after regularization, so arbitrary block couplings matter. To bound them I use nested randomized auxiliaries that reduce residual maximal correlation. Retaining the **signed** product of source and side posterior means in binary transport lets me charge their martingale increments at reciprocal weights.

## Claims

Write $s=\sqrt2-1$, $k=1/\sqrt2$, $b=(1-k)/2$, $G(\sigma)=s/2-D^{\mathrm{bin}}((1+\sigma)/2)$. Information is in bits.

1. **[proved]** Let $\Phi(\sigma)$ be the infimum over all $n$ and joint laws of i.i.d. fair $X^n$ and binary vectors $A,B$ with $I(A;B)\le n\sigma$ of the mean **sum** of side Hamming distortions $d$. Then $2D^{\mathrm{bin}}((1+\sigma)/2)=\Phi(\sigma+)$ for $0\le\sigma\le1$.
2. **[proved]** For every such block law and $0<\delta<1$,
   $$
   s-d\le \frac{\delta}{2}
   +\sqrt{(\ln 2)\sigma(2+\ln(1/\delta))}
   +\frac{(\ln 2)\sigma}{4b\delta}.
   $$
   The same bound holds for $2G(\sigma)$.
3. **[proved]** As $\sigma\downarrow0$,
   $$
   (1-k+o(1))\sqrt{(\ln 2)\sigma}\le G(\sigma)
   \le (1+o(1))\sqrt{\frac{(1-s^2)\ln 2}{8}\,\sigma\ln(1/\sigma)}.
   $$
   Thus $\lim_{\sigma\downarrow0}\ln G(\sigma)/\ln\sigma=1/2$.

## Details

**Claim 1.** For messages $M_1,M_2$ and actual central bit error $e$, the error vector has entropy at most $nh_2(e)$. Thus
$I(A;B)\le I(M_1;M_2)\le n(R_1+R_2-1+h_2(e))$
by data processing and $H(M_1,M_2)\ge n-H(X^n\mid M_1,M_2)$. Limits and closure give the lower bound by $\Phi(\sigma+)$.

Conversely use each block as a supersymbol in lossless-central ZB with constant common variable. Its achievable sum rate is $n+I(A;B)$ since $I(X^n;A)+I(X^n;B)$ is at most this by the chain rule. Time-share equally with the swapped code to equalize both rates and distortions. Vanishing supersymbol error implies vanishing bit error, and bounded remainders cost negligible rate. Take infima at $\sigma+\epsilon$ and pass to closure. See Brolin–Chen–Liu (BCL), (12)–(16), (22).

**Claim 2, conditioning.** Recode bits as signs. Fix $1=\eta_0>\cdots>\eta_L=\delta$. Start with constant $W_0$. Within each positive-probability cell of $W_{j-1}$ choose a finite randomized function $U$ of $(A,B)$ minimizing
$$
 I(A;B\mid U)+\eta_j I(A,B;U),
$$
and append it to form $W_j$. A minimum exists by taking the convex hull of the compact graph of $P\mapsto I_P(A;B)-\eta_j H_P(A,B)$ on the finite simplex and fixing the barycenter. Comparison with constant $U$ and telescoping give
$$
 \sum_{j=1}^L\eta_j I(A,B;W_j\mid W_{j-1})\le n\sigma. \tag{1}
$$

Inside every resulting cell, any further randomized split $V$ of $(A,B)$ satisfies
$I(A;V)+I(B;V)\le(1+\eta_j)I(A,B;V)$.
Otherwise appending that split in this cell improves the minimum by the chain rule. This is the symmetric hypercontractivity ribbon test. Take centered unit-variance $f(A),g(B)$ with correlation $\rho\ge0$ (change sign if needed), $F=f+g$, and $P(V=\pm1\mid A,B)=(1\pm tF)/2$ for small $t$. Expanding binary entropy at $1/2$ gives
$$
 2(1+\rho)^2\le \|\mathbb E[F\mid A]\|_2^2+\|\mathbb E[F\mid B]\|_2^2
 \le (1+\eta_j)2(1+\rho),
$$
where the first inequality projects onto $f,g$. Hence $\rho\le\eta_j$. Constant coordinates have zero covariance directly.

**Posterior increments.** Write $x_j,a_j,b_j$ for the vectors of posterior means of $X^n,A,B$ given $W_j$. Set $m_j=(a_j+b_j)/2$, $z_j=(a_j-b_j)/2$. Use inner product $\langle u,v\rangle=\mathbb E[u\cdot v]/n$, associated norm $\|\cdot\|$, and $\Delta u_j=u_j-u_{j-1}$. For every prefix $l$, independence of the source signs and Pinsker give
$$
 \sum_{j\le l}\|\Delta x_j\|^2=\|x_l\|^2
 \le (2\ln2) I(X^n;W_l)/n\le (2\ln2)I(A,B;W_l)/n.
$$
Indeed $\sum_i I(X_i;W_l)\le I(X^n;W_l)$ and the auxiliaries use only $(A,B)$ and fresh randomness. Multiply these prefix inequalities by $\eta_l-\eta_{l+1}$ with $\eta_{L+1}=0$ and sum. By (1),
$$
 \sum_j\eta_j\|\Delta x_j\|^2\le (2\ln2)\sigma. \tag{2}
$$

Let $C_j$ be the average expected conditional covariance of $A_i,B_i$ given $W_j$. The correlation bound and AM–GM give
$$
 |C_j|\le\eta_j(1-\|m_j\|^2-\|z_j\|^2)\le\eta_j,
$$
also valid at $j=0$. Since $C_j=\langle A,B\rangle-\|m_j\|^2+\|z_j\|^2$, martingale orthogonality gives
$$
 \sum_j\frac{\|\Delta m_j\|^2}{\eta_j}
 \le \frac{Z}{\delta}+\frac{C_0}{\eta_1}
 +\sum_{j=1}^{L-1} C_j(1/\eta_{j+1}-1/\eta_j)-\frac{C_L}{\delta}
 \le Z/\delta+T,
 \tag{3}
$$
where $Z=\|z_L\|^2$, $T=2+\sum_{j=1}^L(\eta_{j-1}/\eta_j-1)$. As $x_0=0$, only equal-time increments contribute to $\langle m_L,x_L\rangle$. Weighted Cauchy–Schwarz in (2)–(3) bounds its magnitude by $\sqrt{(2\ln2)\sigma(Z/\delta+T)}$.

**Transport.** In a terminal cell at one coordinate write $m,z,x$ for the corresponding means and $c$ for the side covariance. The conditional sum distortion is at least both $|m-x|$ (triangle inequality on means) and $(1-m^2+z^2-c)/2$ (side disagreement). Set $r=|m|$. Weight the first bound by $kr$ and the second by $1-kr$. Using $kr|m-x|\ge kr^2-kmx$, the result is at least
$$
 s-kmx+\tfrac{k}{2}(r-s)^2(1+r+s)+b z^2-|c|/2.
$$
The factorization uses $1-s^2=2s$. Thus with $M=\||m_L|-s\|^2$ (componentwise) and $|c|\le\delta$,
$$
 s-d+M/2+bZ\le\delta/2+\sqrt{(\ln2)\sigma(T+Z/\delta)}. \tag{4}
$$
Split the square root and maximize $\sqrt{(\ln2)\sigma Z/\delta}-bZ$ over $Z\ge0$. Take $\eta_j=\delta^{j/L}$ and let $L\to\infty$, so $T\to2+\ln(1/\delta)$. This proves Claim 2, including the operational version by Claim 1 and continuity for fixed $\delta$.

**Claim 3.** Take $\delta=\sqrt\sigma$ and $L=\lceil\ln^2(1/\delta)\rceil$ with the same geometric thresholds for small positive $\sigma$. For $d\le s$, (4) gives $M+Z=o(1)$ uniformly (even $Z\le1$ suffices on the right). For every $j$,
$$
 \|m_j\|^2\ge\|m_L\|^2-Z-|C_j|-|C_L|
 \ge s^2-o(1)-\eta_j-\delta.
$$
Consequently in (3) we can replace $T$ by
$2+\sum_{j=0}^{L-1}(1-s^2+o(1)+\eta_j+\delta)\eta_j(1/\eta_{j+1}-1/\eta_j)$,
splitting $C_0/\eta_1=C_0+C_0(1/\eta_1-1)$. This is $(1-s^2+o(1))\ln(1/\delta)$ since the ratios tend to one and $\sum_{j<L}\eta_j(\eta_j/\eta_{j+1}-1)=O(1)$. Use (4) and absorb $bZ$ as before. The other terms are $O(\sqrt\sigma)$. The bound is trivial for $d>s$ and applies to Claim 1 by using the block bound at $\sigma+\sigma^2$.

For the lower bound use the December 2 ZB construction in bits. With $q=1-k$, $p=1/2-u$, $D=s/2-2qu$, take side masses $(1-p,D,D,p-2D)$ in order $00,01,10,11$ and source equal to their OR. Mix equally with the complemented triple via a common bit $W$. For small $u>0$ all masses are positive, each side error is $D$, and the within-slice covariance is $p-2D-(p-D)^2=su+O(u^2)$. The marginal variance tends to $q(1-q)=s/2$. Expanding KL against the product marginals (the four deviations are plus or minus the covariance) gives $I(A;B\mid W)=2u^2/\ln2+O(u^3)$. Also $I(X;W)=1-h_2(p)=2u^2/\ln2+O(u^4)$. The sum excess is their sum with equal rates feasible by symmetry and BCL (22). Inverting this continuous expansion gives the lower bound.

## Verification

The problem was open with no prior attempt in its directory. Its metadata says `lean_status: pending` and there is no paired frozen statement. I used the written vanishing mean central distortion criterion. This is a pen-and-paper argument without independent review or Lean verification. I checked zero variance cells, decreasing weights in (2), the negative terminal covariance term in (3), and $\sigma=0$ by sending $\delta$ to zero. No numerical estimates enter.

## Dead ends

BCL Theorem 2 gives a criterion used to separate ZB for a ternary example. At the binary OR optimum their centered two-letter perturbation on its support preserves the side-pair marginals and OR rule, so the strict local stability in the December 3 attack below blocks infinitesimal improvement. This leaves finite changes and different supports. A direct converse using $\sum_i I(A_i;B_i)\le I(A;B)$ fails for a repeated shared bit. Here (3) charges each geometric scale a bounded amount, still accumulating a logarithm. I cannot remove it or identify the exact operational constant.

## References

- Related files in `attempts/multiple-descriptions-general/` (no earlier files for this problem). `2026-12-01-claude-opus-5-5-wringing-outer-bound.md` and `2026-12-03-codex-wave-md.md` give quartic converses. `2026-12-08-claude-opus-5-5-transport-covariance-relaxation.md` defines $\Phi$. `2026-12-02-codex-open-network.md` supplies the local inner expansion and `2026-12-03-codex-attack-multiple-descriptions.md` the global ZB benchmark and local stability. I also checked summaries of `2026-11-26-gemini-4-neon.md` and `2026-12-06-claude-opus-5-5-check-zb-sum-curve.md`.
- C. Brolin, J. Chen and Y. Liu, [On the Tightness of the Zhang–Berger Region for Two-Description Coding](https://arxiv.org/pdf/2612.16425), v1, December 10, 2026. Checked abstract, introduction, lossless-central formulas and Theorem 2 with its two-letter comparison. Their general negative result uses a different alphabet and distortion.
- S. Beigi and A. Gohari, [Monotone Measures for Non-Local Correlations](https://arxiv.org/pdf/1409.3665), (8), Lemma 1 and the local convexity argument. O. Kosut, [A Second-Order Converse Bound for the Multiple-Access Channel via Wringing Dependence](https://par.nsf.gov/servlets/purl/10358329), checked Section III excerpts on wringing, hypercontractivity and maximal correlation.
- Web searches included “binary multiple descriptions Zhang Berger outer bound binary source 2025 2026 excess rate”, “multiple descriptions wringing excess binary converse”, and “hypercontractivity ribbon mutual information maximal correlation”. I found no matching multiscale binary converse in the checked material. The improvement claimed here is relative to the cited repository bounds, without a priority claim.
