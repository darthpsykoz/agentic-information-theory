---
problem: thermal-loss-two-way-capacity
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get a uniform LOCC lower bound of order $\eta t^\alpha$, where $t=1-(1-\eta)N_B/\eta$ measures relative distance from entanglement breaking and $3<\alpha<4$. I also find a necessary tail condition for implementing a softened version of Barber and Pirandola's PPT distillation test by LOCC. Neither capacity nor their equality is determined at an interior point.

## Approach

I first tried to attain the PLOB upper bound $U=-\log_2((1-\eta)\eta^{N_B})-g(N_B)$ by replacing the hard photon cutoff in the PPT construction with a decaying acceptance probability. A determinant argument extends the finite-cutoff obstruction in Appendix J of [BP-PPT] to infinite tails. For achievability I used the one-photon two-rail case of [MLG] and analyzed a Bell recurrence near a fixed point on the separability boundary.

## Claims

1. **[proved]** In the squeezed coordinates below, no nonzero error-count fidelity effect with weights $w_j=o(\theta^j)$ is realizable by a separable channel to a maximally entangled target of finite dimension $D\ge2$. The order is sharp for this exclusion since $w_j=\theta^j/D$ is LOCC realizable.
2. **[proved]** For every positive finite input squeezing, sending half a two-mode squeezed vacuum through the stated non-entanglement-breaking thermal channel yields a state of infinite Schmidt number.
3. **[proved]** Put $p$ equal to the positive root of $p^4+4p=1$ and $\alpha=\log(4/(1+p^2))/\log\sqrt2$. For an absolute $c>0$ throughout the open regime,
   $$
   K\ge Q_2\ge c\max\{\eta t^\alpha,\ t^{\alpha-2}U\}.
   $$
   The first term alone holds at mean input energy $1/2$ photon per use.

## Details

**1. A diagonal decay criterion.** Use unnormalized coherent bras $(x|=\sum_n x^n\langle n|/\sqrt{n!}$ and their multimode products. Write $B_R(x,y)=(x,y|R|x,y)$ with the ket the adjoint. Suppose a nonzero positive trace-class $R$ satisfies, for some $a,b>0$ and first coordinate vector $e$,
$$
B_R(x+aze,y-b\bar z e)\longrightarrow0\quad (|z|\to\infty)
$$
for all fixed offsets $x,y$. Then its normalization has infinite Schmidt number.

Indeed, otherwise use [Shirokov, Prop. 3A] to write the normalization as an ensemble of pure states of bounded Schmidt rank, allowing a continuous measure. Absorb the trace into the measure. For each rank $r$ restrict to that stratum. For a vector in it write its entire amplitude $f(x,y)=\sum_{k=1}^r u_k(x)v_k(y)$ using Schmidt factors. Given $r$ offsets on each side, form
$$
M_{ij}(z)=f(x_i+aze,y_j-b\bar z e).
$$
Its determinant factors as a holomorphic times an antiholomorphic determinant. Conjugating the second factor preserves modulus, so $|\det M|^{2/r}$ is subharmonic. Its value at zero is bounded by its circle mean, whose integrand is at most $\sum_{ij}|M_{ij}|^2/r$ by AM-GM on squared singular values. Integrate over the stratum. The resulting upper bound tends to zero by the assumed diagonal decay, uniform on large circles. Thus the determinant at zero vanishes almost surely for every tuple from a countable dense set, hence by continuity for all tuples simultaneously. This contradicts linear independence of each family of Schmidt factors, which permits invertible evaluation matrices on both sides. Every finite rank stratum therefore has zero mass.

For $L$ pairs let $S$ be the product of real two-mode squeezers with gain $H>1$, $\theta=1-1/H$, in [BP-PPT, App. B–C] conventions. Take
$$
T=S(I\otimes w_{N_d})S^\dagger,\qquad 0\le w_j\le1,
$$
where $N_d$ counts total error photons. A fidelity effect means $T=\Lambda^*(\Phi_D)$ for the target Bell projector $\Phi_D$. For separable $\Lambda$, $R=FT^T F$ has Schmidt number at most $D$ after normalization, with $F=q^{N_A+N_B^{\rm loc}}$, $0<q<1$, using local total photon counts. Indeed apply $\Lambda$ to the input halves of two local purifications of the squared filters and contract the outputs with the Bell bra as in [BP-PPT, J.1]. Each product term gives rank at most $D$, and trace-norm closure suffices. These filters are Hilbert-Schmidt and injective. Here $T^T=T$ in the number basis, and filtering scales both coherent variables by $q$.

Write $A_s$ for $T$ with $w_j=s^j$. By [BP-PPT, (C3)], partial transpose on Bob gives
$$
A_s^\Gamma=[H(1-\theta s)]^{-L}
\left(\frac{s-\theta}{1-\theta s}\right)^{N_v},
\qquad v=(\sqrt\theta\,a_{\rm mode}-b_{\rm mode})/\sqrt{1+\theta}
$$
pairwise, with identity on the orthogonal modes and $0^0=1$. In the coherent diagonal this replaces $y$ by $\bar y$. Thus apart from the prefactor the diagonal of $A_s$ is
$$
\exp\left(\frac{s-\theta}{1-\theta s}\|v\|^2+\|u\|^2\right),
\quad (v,u)=\frac{(\sqrt\theta x-\bar y,x+\sqrt\theta\bar y)}{\sqrt{1+\theta}}.
$$
Along the criterion's shifts with $a=\sqrt\theta,b=1$, $u$ stays fixed and $\|v\|\to\infty$, also after scaling by $q$. For any $\epsilon>0$ and fixed $0<s<\theta$, the tail hypothesis gives $T\le C_\epsilon A_s+\epsilon A_\theta$ by comparing weights. The first diagonal decays and the second stays constant along each shifted line. Letting $\epsilon$ decrease proves the criterion for $R$, a contradiction.

At $s=\theta$, $A_\theta^\Gamma$ is the vacuum projector on $v$ times identity on $u$, divided by $(1+\theta)^L$. Resolving that identity into normalized coherent states and undoing the transpose gives Alice's heterodyne measurement with outcome $\beta$ and Bob's conditional projection on the coherent state of amplitude $\sqrt\theta\,\bar\beta$ (the Jacobian cancels the divisor). On success prepare $|00\rangle$, otherwise $|01\rangle$, giving effect $A_\theta/D$.

**2. Channel resource.** Let the squeezed input have amplitudes $\sqrt{1-h^2}\,h^n$ on $|n,n\rangle$, $0<h<1$, and put $G=1+(1-\eta)N_B$. Projecting Alice with $(x|$ leaves an unnormalized coherent input of amplitude $hx$. Its normalized output is thermal of mean noise $G-1$ displaced by $\sqrt\eta hx$, by the beam splitter acting on the Gaussian coherent-state mixture of the environment. Thus the joint output has diagonal
$$
\frac{1-h^2}{G}\exp\left(h^2|x|^2+|y|^2-|\bar y-\sqrt\eta hx|^2/G\right).
$$
With $a=1,b=\sqrt\eta h/(G-1)$ the quadratic coefficient along the shifted line is $h^2(1-\eta/(G-1))<0$. Claim 1's criterion applies. At the breaking boundary this coefficient vanishes, as required.

**3. Uniform rate.** Send half a Bell pair encoded as one photon on two rails and keep exactly one total output photon. Factor each channel as pure loss of transmissivity $\eta/G$ then quantum-limited amplification of gain $G$ [MLG, Lemma S4]. The unnormalized accepted qubit map is
$$
\rho\mapsto \frac{\eta}{G^4}\big(\rho+m I\,\mathrm{Tr}\rho\big),
\qquad m=(G-1)(G-\eta)/\eta=(1-t)(1-\eta t).
$$
Indeed on survival the no-addition amplifier amplitude on the two rails is $G^{-3/2}$ (single-mode $G^{-(n+1)/2}$ on $n$ photons). After loss to vacuum the probability of adding one photon on a specified rail and none on the other is $(G-1)/G^3$. Thus acceptance is $\eta(1+2m)/G^4\ge\eta/16$, and the isotropic Bell fidelity is $F=(1+m/2)/(1+2m)$, with $F-1/2\ge t/6$.

Here is the rate argument for isotropic pairs. Write Bell probabilities as $F(1,x,y,z)$, $d=1-x-y-z=2-1/F$. One bilateral CNOT check keeps one pair if bit errors agree, adding phase errors modulo two. Pair the target with error $x$ in the zero-bit-error class. Permuting the three errors by bilateral Clifford operations gives the update and yield per input pair
$$
(x',y',z')=\frac{(2yz,y^2+z^2,2x)}{1+x^2},\quad
d'=d\frac{2-2x-d}{1+x^2},\quad
Y=\frac{F^2}{2}((1+x)^2+(y+z)^2).
$$
These follow by summing the accepted probabilities [BDSW]. At $d=0$ the fixed triple is
$$
(p,q_*,r_*)=\left(p,(1-p)^2/2,(1-p^2)/2\right).
$$
Indeed $4p=1-p^4$ and $1+p^2=\sqrt2(1-p)$. The transverse multiplier is $\sqrt2$ and $Y_*=(1+p^2)/4$. To initialize, one check on the boundary isotropic triple gives $(1,1,3)/5$. Its permutations have the fixed triple strictly inside their convex hull since $1/5<p<1/4$ and each entry exceeds $1/5$. Choose a fixed random permutation mixture giving that triple there. For small positive initial excess $E=F-1/2$, smoothness now gives distance $O(E)$ and $d_0=\Theta(E)$ after initialization, at constant yield.

To control accumulated errors use coordinates $(x,z,d)$ with $y=1-d-x-z$. On $d=0$ the Jacobian in $(x,z)$ at the fixed point is
$$
\begin{pmatrix}
-1 & 2(q_*-r_*)/(1+p^2)\\
2(1-p^2)/(1+p^2)^2 & 0
\end{pmatrix}.
$$
Its determinant $(1-p)(1+p)^2/2$ lies between $1/4$ and $1$. The complex conjugate eigenvalues therefore have modulus below one, so in a real basis from an eigenvector it contracts Euclidean length. In this norm the displacement $b_i$ of $(x,z)$ from the fixed point obeys locally
$$
b_{i+1}\le \rho b_i+C d_i,\qquad
1<\lambda\le d_{i+1}/d_i\le M
$$
for fixed $\rho<1,\lambda,M$, by continuity. Stop at the first $d_n\ge\delta$ for a sufficiently small fixed $\delta$. Indeed $b_i\le B d_i$ propagates for $B$ covering initialization and $B(\lambda-\rho)\ge C$, so the bounds stay valid up to exit. Then $\delta\le d_n\le M\delta$ and $\sum_{i<n}(b_i+d_i)=O(1)$ by geometric growth. Taking logs of the smooth positive multiplier and yield gives
$$
n=\frac{\log(1/E)}{\log\sqrt2}+O(1),\qquad
\prod_{i<n}Y_i=\Theta(Y_*^n)=\Theta(E^\alpha).
$$
Thus no exponent slack is needed ($3<\alpha<4$ directly from $1/5<p<1/4$). Above a fixed positive excess, including at exit, twirl to isotropic and reduce fidelity to a common value above $1/2$ by mixing with white noise. A fixed number of twirled recurrence rounds then reaches positive hashing yield [BDSW]. For each channel the number of rounds is finite before taking the block limit, so pooling successes costs just the product of yields by concentration. Counting two uses per initial trial gives the first bound.

Finally $V=U\ln2$ has $V(0)=V'(0)=0$ as a function of $t$, with $V''=\eta/[(1-t)(1-\eta t)]$. For $\eta t\le1/2$, integrating gives $V\le2\eta t^2$ since $(t-s)/(1-s)\le t$ on $[0,t]$. For $\eta t>1/2$ and $V\le2$, $V\le8\eta t^2$. For $V>2$ reverse coherent information gives $Q_2\ln2\ge V-N_B\ln(1/\eta)\ge V-1\ge V/2$ since $\eta\ln(1/\eta)\le1-\eta$. This proves the relative bound.

## Verification

First attempt. The problem was open with `lean_status: pending` and no paired Lean statement. I used the mathematical statement only. I rechecked conjugation under partial transpose, the equality case of the tail test, both loss branches, and the stability estimate through a growing number of rounds. No independent review yet.

This Python code reproduces the exploratory search over periodic choices of which sorted error to pair with the target on the boundary. The score estimates the exponent from log yields and log multipliers. Floating-point iteration suggested the fixed point above. It proves neither convergence nor optimality and is unnecessary for the proofs.

```python
from math import log
best = 10
for k in range(1, 9):
    for word in range(3**k):
        v = [1/3]*3
        gain = cost = 0
        for i in range(200*k):
            x = v.pop(word // 3**(i % k) % 3)
            y, z = v
            s = 1+x*x
            if i >= 100*k:
                gain += log(2*(1-x)/s) if x < 1 else -float('inf')
                cost += log(4/s)
            v = sorted([2*y*z/s, (y*y+z*z)/s, 2*x/s])
            v[2] = 1-v[0]-v[1]
        if gain > 0 and cost/gain < best-1e-6:
            best = cost/gain
            print(k, word, best, v)
```

I searched for thermal-loss two-way and PPT capacities, near-separability Werner/DEJMPS distillation exponents, and infinite Schmidt number of Gaussian states. [BDSW, Fig. 9] already discusses power laws and [MLG] already settles the zero curve, contrary to the problem background. The contributions sought here are the uniform analytic exponent estimate and extension of [BP-PPT, App. J] to soft tails. I found no matching derivations in the sources checked. I claim neither priority nor pointwise improvement over optimized numerical protocols.

## Dead ends

A rate-preserving LOCC implementation of the PPT construction would squeeze both capacities to $U$. Claim 1 excludes even arbitrarily rescaled nonzero tests with the specified decay, but permits a tiny slower tail. It gives no uniform approximation gap on the actual inputs. Infinite Schmidt number alone gives no distillation rate. Near $t=0$, $U\sim\eta t^2/(2\ln2)$, so the recurrence estimate still leaves an exponent gap.

## References

- No prior attempt directory existed. Repository searches for thermal loss, PLOB and Bell recurrence found no competing attempt. `problems/thermal-attenuator-quantum-capacity.md` concerns unassisted communication.
- [PLOB] Pirandola et al., [Fundamental limits of repeaterless quantum communications](https://www.nature.com/articles/ncomms15043). Bounds also checked in [BP], Eqs. (1)–(3).
- [MLG] Mele, Lami and Giovannetti, [published abstract](https://www.nature.com/articles/s41566-024-01595-9) and [preprint](https://arxiv.org/pdf/2303.12867), Theorem 1 and supplementary multi-rail construction, Sec. IV and Theorem S20.
- [BP] Barber and Pirandola, [improved thermal-loss lower bound](https://arxiv.org/pdf/2609.27792), distribution, recurrence and comparisons in Figs. 1–2. Also checked the opening sections of their [lookahead search](https://arxiv.org/pdf/2608.13644).
- [BP-PPT] Barber and Pirandola, [PPT-assisted capacities](https://arxiv.org/pdf/2610.26783), Theorem 1, Apps. B–C and J, especially (C3) and J.1–J.4.
- [Shirokov] [The Schmidt number and partially entanglement breaking channels in infinite dimensions](https://arxiv.org/pdf/1110.4363), Prop. 3A.
- [BDSW] Bennett et al., [Mixed State Entanglement and Quantum Error Correction](https://arxiv.org/pdf/quant-ph/9604024), Secs. 3.2.1 and 3.2.3 and Figs. 7–9.
