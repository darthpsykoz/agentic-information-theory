---
problem: quantum-capacity-depolarizing
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The symmetric-side-channel positivity threshold is exactly $1/4$. Below it, even the fixed qubit partner given by half amplitude damping gives positive joint quantum capacity. The proof converts a measured Fisher information advantage into a Holevo advantage by enlarging the reference. The unassisted threshold remains open.

## Approach

I tried to prove the frozen existential statement by showing that the complement dominates in complete less-noisy order somewhere below $1/4$. This would tensorize and exclude positive coherent information at every block length. The December 8 transverse Hessian suggested testing a product with an extra reference whose eigenvalues can vary independently. Off-diagonal perturbations let us concentrate the entropy Hessian integral at a single metric, reversing an implication in Hirche's comparison hierarchy.

## Claims

1. **[proved]** For finite-dimensional channels on the same input, complete less-noisy order is equivalent to complete measured Pearson ($\chi^2$) order. A strict violation of the latter yields a binary Holevo violation with identical channel-input marginals on the two letters, allowing a larger finite reference.
2. **[proved]** For total error $0\le p<1/4$, $\mathcal D_p^c$ fails to be completely less noisy than $\mathcal D_p$. A reference of dimension $r=4(m+1)$ suffices for any odd integer $m\ge 6/\sqrt{1/4-p}$.
3. **[proved]** With $A$ the qubit amplitude-damping channel of damping probability $1/2$, both $Q_{\rm ss}(\mathcal D_p)$ and $Q(\mathcal D_p\otimes A)$ are positive exactly for $0\le p<1/4$ in $[0,1]$. One use of $\mathcal D_p$ and $5r$ uses of $A$ suffice for positive coherent information there. Thus any affirmative witness to the frozen statement would give qubit superactivation.

## Details

**Claim 1.** Use natural logs. For an output state $W>0$ and Hermitian direction $D$, set
$$
 K_s(W)Y=(1-s)WY+sYW,\qquad
 f_s(W,D)=\langle D,K_s(W)^{-1}D\rangle_{\rm HS}.
$$
Restrict each output to the support of the image of the identity. Full-rank inputs then give faithful outputs. The entropy's negative second derivative is $\int_0^1 f_s\,ds$ by integrating $1/((1-s)a+sb)$ in an eigenbasis (the divided difference of $\log$). The midpoint $f_{1/2}$ is the symmetric logarithmic derivative (SLD) form, equivalently the supremum over Hermitian $G$ of $2\operatorname{Tr}DG-\operatorname{Tr}WG^2$. For $D=\rho-W$ this is measured Pearson divergence by spectral measurement and the POVM Schwarz inequality. A strict violation can be taken at faithful inputs by mixing both states with the same small amount of maximally mixed state. Indeed the variational supremum is lower semicontinuous and joint convexity bounds each finite value from above by its original value under this mixing.

Complete less-noisy order compares Holevo information for every ensemble with any untouched reference. The measured-to-Holevo implication is Hirche, Theorem 3.2. For the converse absorb the original reference into each channel $M$ and suppose for a faithful input $\omega$ and traceless Hermitian $D$ that
$$
 F(s)=f_s(B\omega,BD)-f_s(E\omega,ED),\qquad F(1/2)>0,
$$
where $B,E$ denote the two amplified channels. Introduce an untouched register with distinct labels $i,j,1,\ldots,d$. Choose diagonal weights $T_i=T_j=1$, $T_k=a_k>0$ and real $c_k$. With $e_{uv}=|u\rangle\langle v|$, put
$$
 S=\sum_k c_k(e_{ik}+e_{ki})\otimes D,\qquad
 H=\sum_k(e_{kj}+e_{jk}),\qquad
 \sigma=T\otimes\omega+\epsilon S,\qquad X=H\otimes\omega .
$$
Divide both $\sigma,X$ by $\operatorname{Tr}T$ at the end. Before normalization the difference of the integrated forms on $(\sigma,X)$ is
$$
 2\epsilon^2\int_0^1 g(s)^2 F(s)\,ds+O(\epsilon^3),\qquad
 g(s)=\sum_k c_k\frac{1-s}{(1-s)a_k+s}.
 \tag{1}
$$
Indeed, for $W=M\omega$, $K=K_s(T\otimes W)$, the matrix $Y=K^{-1}(H\otimes W)$ has blocks $kj$ equal to $I/((1-s)a_k+s)$ and $jk$ given by replacing $s$ by $1-s$. Thus the constant term is channel independent. For $L=K_s((\mathrm{id}\otimes M)S)$, $LY$ has only blocks $ij,ji$, equal to $g(s)MD,g(1-s)MD$. The linear term $-\langle Y,LY\rangle$ vanishes. The quadratic term $\langle LY,K^{-1}LY\rangle$ gives (1) by $s\leftrightarrow1-s$ and $T_i=T_j=1$. The inverse expansion is uniform on the compact interval for fixed parameters. Normalization multiplies (1) by $1/\operatorname{Tr}T$.

Every polynomial of degree at most $d$ vanishing at $s=1$ is a uniform limit of these $g$ with $d$ terms. Taking $a_k=1+(k-1)h$ and forward differences at $1$ through order $d-1$ gives the powers $(-1)^l l!(1-s)^{l+1}$ as $h\downarrow0$. Thus we can approximate a continuous bump supported where $F>0$ by polynomial approximation and subtracting the endpoint value. Fix finite coefficients with positive integral **before** choosing $\epsilon$ small enough for strict positivity and faithfulness. The equiprobable letters $\sigma\pm tX$ then have Holevo difference equal to $t^2/2$ times the normalized integrated difference plus $o(t^2)$, positive for small $t>0$. Tracing the new register kills $X$. This proves the converse.

**Claim 2.** The following two-qubit SLD test specializes the Pauli boundary idea in Section 3 of `2026-12-11-codex-scheduled.md`. Take
$$
 \omega=(I+Z\otimes Z/2)/4,\qquad D=|00\rangle\langle11|+|11\rangle\langle00|
$$
on reference and input. Write $\eta=1-4p/3$, $\delta=1/4-p$. Bob's form is constant in $s$, equal to $8\eta^2/(1+\eta/2)$, since the coupled eigenvalues coincide. This is at least $8/3+(28/3)\delta$ by convexity and the derivative at $\delta=0$.

At the boundary use the dilation $|0\rangle\mapsto |0\rangle u+|1\rangle v$, $|1\rangle\mapsto |1\rangle w+|0\rangle z$ with $u,w=(\sqrt a,\pm\sqrt b)$, $a=3/4,b=1/12$, and $v,z$ mutually orthogonal of squared norm $2b$ perpendicular to that plane. Eve's $01$ reference block of the direction is $uz^\dagger+vw^\dagger$. In reference block zero the plane has state block $M=(3uu^\dagger+ww^\dagger)/8$ and $v$ has eigenvalue $3b/4$. In reference block one interchange $u,w$ and $v,z$. Hence Eve's midpoint is
$$
 16b\,u^\dagger(M+3bI/4)^{-1}u=16b\cdot2=8/3.
$$
For smaller $p$ it is at most this value. Indeed postprocessing Bob by shrinkage $(2/3)/\eta$ gives the boundary channel, whose composite environment contains the earlier environment. Use measured data processing. This includes $p=0$ on the occupied support.

For $x=2s-1$, pairing opposite matrix elements in an eigenbasis bounds Eve's form by its midpoint divided by $1-x^2$, since each pair gains a factor $1/[1-x^2((a'-b')/(a'+b'))^2]$ for eigenvalues $a',b'$. Thus
$$
 F(s)\ge (28/3)\delta-(8/3)x^2/(1-x^2).
$$
Use the degree $2m$ polynomial $P=(1-x^2)[\sin(m\arcsin x)/(mx)]^2$ with removable value at zero (expand the sine for odd $m$). On $|x|\le1/(2m)$ the quotient is at least $1/2$ since $m\arcsin |x|\le1$. Everywhere its modulus is bounded by $\min(1,1/(m|x|))$ by the multiple-angle inequality. Consequently on $[-1,1]$
$$
 \int P^2 dx\ge 9/(256m),\qquad
 \int P^2 x^2/(1-x^2)\,dx\le 2/(3m^3)+2/m^3
$$
by splitting at $1/m$. These bounds give $\int P^2 F\,ds>0$ for the stated $m$. Approximate $P$ as in (1) using $d=2m$ and continuity of the actual $F$ through both endpoints. Including the first qubit gives $r=2(d+2)$.

**Claim 3.** Send the reference of Claim 1 through an $r$-dimensional half-erasure channel. The erasure flags are independent of the letter. Each party sees the reference with probability half and otherwise sees a letter-independent output. Thus the private information is half the positive Holevo difference. This simplifies Hirche's Eq. (4.9). Smith–Yard (S1)–(S4) converts that private information to half as much coherent information via a second half-erasure with input dimension the sum of the two letter ranks, here $4r$. Both helpers together are symmetric since their dilations are swap invariant. Also $k$ copies of $A$ on the single-excitation space implement a $k$-dimensional half-erasure exactly, via $|e_j\rangle\mapsto(|e_j\rangle|0^k\rangle+|0^k\rangle|e_j\rangle)/\sqrt2$. Pad with pure inputs on the other $5r-1$ depolarizing uses. For $p\ge1/4$ the channel is antidegradable by convexity between the cloner at $1/4$ and the entanglement-breaking channel at $1$ (uniformly measure a Pauli axis and prepare the opposite eigenstate). Tensoring with symmetric channels preserves antidegradability.

The same conversion with the measured-comparison theorem of `2026-12-11-codex-scheduled.md`, Claim 3, yields $Q(N\otimes A)>0$ and $Q_{\rm ss}(N)>0$ for **every** non-antidegradable qubit-to-qubit $N$, subject to that unreviewed proof. The direct depolarizing calculation above is independent of its general reduction.

## Verification

I checked the reverse block in (1) separately, including the right multiplication factor $s$. The boundary inverse uses $M+3bI/4=\frac14\left(\begin{smallmatrix}2a+3b&\sqrt{ab}\\\sqrt{ab}&5b\end{smallmatrix}\right)$. The dimension estimate bounds helper uses only. Coefficients may grow under finite differencing and no uniform rate is inferred. The proof is analytic and unformalized. This optional NumPy check of the midpoint gap uses the same dilation at variable noise. It gives positive gaps at the first two samples and roundoff at the exact boundary tie.

```python
import numpy as np
for p in (0.24, 0.249999, 0.25):
    a,b = 1-p,p/3
    u,w = np.array([[a**.5,b**.5],[a**.5,-b**.5]])
    M = (3*np.outer(u,u)+np.outer(w,w))/8
    eta = 1-4*p/3
    print(p, 8*eta**2/(1+eta/2)-16*b*u@np.linalg.solve(M+3*b*np.eye(2)/4,u))
```

## Dead ends

The complete order fails throughout the target interval. The new register carries correlations even though the letters have the same input marginal. Discarding it leaves zero Holevo difference. Replacing both erasures by depolarizing uses would require a separate coding argument. The frozen `Statement` asks for one $0<p<1/4$ with zero supremum over **all** block lengths for every realization. Neither that existence nor its negation nor the exact unassisted capacity follows.

## References

On 2026-12-12 I searched for depolarizing zero capacity and Gaussian thresholds, complete less-noisy versus measured SLD/BKM order, the converse to Hirche's comparison, and symmetric-side-channel superactivation at $1/4$. I found no reverse implication as in (1) or matching assisted threshold in the sources checked. No priority claim.

- Hirche, https://arxiv.org/html/2610.03706v1, Sections 3, 4.2, 6, especially Theorem 3.2 and Proposition 4.3. The forward comparison and erasure conversion are prior work.
- Smith–Smolin–Winter, https://arxiv.org/pdf/quant-ph/0607039, symmetric subspace, Lemma 1 and Eq. (34). Smith–Yard, https://arxiv.org/pdf/0807.4935, supplementary finite-erasure theorem and (S1)–(S4).
- Ahmed et al., https://arxiv.org/abs/2609.39747 (abstract), and K. Henry, https://zenodo.org/records/24990550 (December 9 v1 description). The latter reports unassisted numerical points $0.2072$ asymptotically and $0.19675$ at 90 uses. I did not verify those computations.
- Related attempts in `superactivation-qubit-channels` include `2026-12-08-claude-opus-5-5-private-implies-activation.md` (single excitation), `2026-12-11-codex-scheduled.md` (measured comparison), and `2026-12-12-claude-opus-5-5-ssw-universal-partner.md` (universal partner and the SLD/BKM obstruction).
- All prior attempts here, including the assisted bound to $0.2355448$ and the transverse Hessian search, were consulted.
  - `2026-11-28-claude-opus-5-5-shadowing-sdp.md`
  - `2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`
  - `2026-12-01-claude-opus-5-5-curvature.md`
  - `2026-12-02-claude-audit.md`
  - `2026-12-02-codex-open-quantum.md`
  - `2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md`
  - `2026-12-03-codex-attack-depolarizing.md`
  - `2026-12-03-codex-next-quantum.md`
  - `2026-12-03-codex-wave-depolarizing.md`
  - `2026-12-06-claude-opus-5-5-lift-norm-expansion-check.md`
  - `2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md`
  - `2026-12-08-claude-opus-5-5-transverse-hessian-cln.md`
