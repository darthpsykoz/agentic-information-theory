---
problem: mahler-volume-product
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

This is an unverified alternative proof of the full symmetric inequality already claimed in OpenAI's September 2026 preprint [O]. I retain its lens and simplex argument, replacing the holomorphic mass estimate by differentiation in the row radii. The refinement bounds the normalized Mahler excess below by an expected count of nonzero complex roots.

## Approach

Write a symmetric polytope as \(K=\{x:|b_i x|\le1,\ i=1,\ldots,m\}\) with nonzero spanning real rows, retaining only the strongest strip on each row line. Extend rows complex-linearly. Write \(B_I\) for the matrix of a basis of rows in index order. Use the map of [O, Lemma 3.1]
\[
 F(w)=\frac8{\pi^2}\sum_{k\ge0}\frac{(-1)^k w^{2k+1}}{(2k+1)^2},
 \qquad D=F(\mathbb D),\quad g=F^{-1}.
\]
For independent uniform phases let \(a_i=e^{i\theta_i}\). Let \(S\) sum over bases the probabilities that \(z=B_I^{-1}(F(a_i))_{i\in I}\) satisfies \(b_jz\in\overline D\) for all \(j\). To prove \(S\ge1\), move the radii together and group boundary terms from different bases.

## Claims

1. **[proved]** For each rank-\(n\) set \(J\) of \(n+1\) rows let \(c_j\) be its alternating signed maximal minors (delete row \(j\)). Count with multiplicity the roots \(0<|\zeta|<1\) of
   \[
   \sum_{j\in J} c_j F(a_j\zeta)=0
   \]
   for which the unique solution of \(b_jz=F(a_j\zeta)\) on \(J\) satisfies \(b_lz\in F(|\zeta|\mathbb D)\) for every \(l\notin J\). Denote this count by \(N_J\). Then \(S\ge1+\sum_J\mathbb E N_J\).
2. **[proved]** For these polytopes \(n!P(K)/4^n\ge S\), hence \(P(K)\ge4^n/n!\) for every origin-symmetric convex body in every positive dimension.
3. **[proved]** For \(K=[-1,1]^4\cap\{|\sum_i x_i|\le1\}\), the root contribution alone is at least \(4(10^{-3}/\pi)^4\).

## Details

**1. Differentiation.** First take \(a_i=e^{s_i+i\theta_i}\) with independent log radii of smooth compactly supported densities \(\rho_i\) in \((-\infty,0)\), independent of the phases. Write \(H_i(u)=\int_u^\infty\rho_i(s)\,ds\). For \(t\le0\) define \(S(t)\) using \(F(e^t a_i)\) on a basis and requiring \(b_jz\in F(e^{t+s_j}\mathbb D)\) off it, averaging over radii and phases.

On \(\Omega=\{z:b_i z\in D\ \forall i\}\) put
\[
 w_i=g(b_i z),\quad u_i=\log|w_i|,\quad p_i=w_i F'(w_i).
\]
Evaluate \(\rho_i,H_i\) at \(u_i-t\). For each \(J\) write \(q_i=c_i p_i\) on \(J\). Then
\[
 S'(t)=\frac1{(2\pi)^n}\sum_J\int_\Omega
 \frac{|\sum_{i\in J} q_i|^2}{\prod_{i\in J}|p_i|^2}
 \prod_{i\in J}\rho_i\prod_{l\notin J}H_l\,dV_{2n}(z). \tag{1}
\]
Indeed translate by \(t v_i\), initially with \(v_i=1\). Holding basis samples fixed, conditional success is the product of off-basis tails \(H_j(u_j-tv_j)\). These extend smoothly by one at \(w_j=0\) and by zero outside \(D\) in the row coordinate, since radii locally stay in a compact subinterval of \((0,1)\). Thus differentiation under the compact sample integrals is valid. Differentiating factor \(j\notin I\) gives \(\rho_j(v_j-\dot u_j)\). For \(J=I\cup\{j\}\), \(c_j\ne0\), and
\[
 v_j-\dot u_j=\Re\left(\frac{\sum_{i\in J}v_i q_i}{q_j}\right)
\]
where \(\rho_j\ne0\). This follows by differentiating \(\sum_{i\in J} c_i b_i z=0\), since \(b_i\dot z=v_i p_i\) on \(I\) and \(\dot u_j=\Re(b_j\dot z/p_j)\).

The log-radius and phase measure of the basis has Jacobian relative to \(dV_{2n}(z)\)
\[
 |\det B_I|^2/\prod_{i\in I}|p_i|^2
 = |q_j|^2/\prod_{i\in J}|p_i|^2
\]
by the complex derivative of \((\log w_i)_{i\in I}\) in local branches. Densities and remaining tails now agree for all deletions. Summing gives numerator
\(\Re((\sum v_i q_i)\overline{\sum q_i})\), since zero cofactors contribute zero. This proves (1) and its directional variant with translated arguments \(u_i-tv_i\). Denominators only matter on density supports.

**Initial value.** For \(F(w)=w\) on the whole plane, the calculation allows arbitrary translations and compact log-radius supports. All derivatives vanish since \(\sum q_i=\sum c_i b_i z=0\). Translate the radii outside a fixed basis sufficiently far upwards. Its constraints bound \(z\) uniformly, so it always succeeds and no other basis can succeed. Thus the linear sum is one. As \(t\to-\infty\), dividing the lens samples by \(e^t F'(0)\) gives precisely this linear limit, also for testing remaining coordinates by the inverse expansion at zero. Ties are null by independence and continuity of each off-basis radius. Dominated convergence gives \(S(-\infty)=1\). Already (1) yields \(S(0)\ge1\).

**Root interpretation.** Integrate (1) over \(-\infty<t<0\). In each \(J\) fix one \(j\) with \(c_j\ne0\) and undo the basis change for \(I=J\setminus\{j\}\). The remaining integrand against basis sample probability and \(dt\) is
\[
 \left|\frac{\sum_{i\in J} q_i}{q_j}\right|^2\rho_j(u_j-t)\prod_{l\notin J}H_l(u_l-t).
\]
Insert a common independent uniform phase \(\psi\) in the basis samples, preserving their joint law. With \(\zeta=e^{t+i\psi}\), put \(z(\zeta)=B_I^{-1}(F(a_i\zeta))_{i\in I}\) and
\[
 A(\zeta)=g(b_j z(\zeta))/\zeta .
\]
Where defined and nonzero in the punctured disk,
\(\zeta A'/A=-\sum_{i\in J} q_i/q_j\) by the row relation. Thus the squared factor is the real Jacobian from \((t,\psi)\) to \((\log|A|,\arg A)\). By change of variables counting preimages, \(dt\,d\psi/(2\pi)\) times this factor and \(\rho_j\) integrates against the law of \(a_j\), counting solutions \(A(\zeta)=a_j\). Indeed partition into countably many injective pieces off critical points, whose images are null, with constant components contributing zero almost surely. Each solution is precisely a root as in Claim 1 by invertibility of \(F\) and the unique row relation. The tails integrate the strict tests \(b_l z\in F(|a_l\zeta|\mathbb D)\). Tonelli gives \(S(0)=1+\sum_J\mathbb E N_J\) with these randomized radii and tests.

Finally take \(s_i=\epsilon U_i\) with independent smooth densities for \(U_i\) supported in \((-2,-1)\), and let \(\epsilon\downarrow0\). The series is continuous on the closed disk, so any subsequential success limits to success in the closed lens, giving \(\limsup S(0)\le S\). Almost surely the limiting linear coefficient of each root equation is nonzero by conditioning on one phase with nonzero cofactor. Any finite selection of distinct admissible roots persists with multiplicities in disjoint small disks by Rouché's theorem, since strict tests persist by continuity. Fatou gives Claim 1.

**2. Passing to volumes** (following [O, §§3, 5.1, 6]). On the right semicircle \(w=e^{is}\), differentiation by analytic continuation gives \(dF/ds=8i\arctan(w)/\pi^2\). The logarithm formula gives \(\arctan(w)=\pi/4+\tfrac i2\operatorname{artanh}(\sin s)\). Thus \(F=\lambda(x)+ix\) with \(x=2s/\pi\), \(\lambda''(x)=-\sec(\pi x/2)\), and \(\lambda(\pm1)=0\) by the series. Reflection gives the other graph \(-\lambda(x)+ix\). These form a positively oriented simple boundary, so the argument principle on disks increasing to the unit disk gives univalence onto the intervening lens (boundary images of interior points are excluded by openness). A uniform phase gives a fair independent branch sign and uniform \(x\in[-1,1]\).

An extra row has at least two nonzero basis coefficients. Conditioning on the other phases, the weighted sum of these two boundary curves has nonzero planar Jacobian almost everywhere by strict monotonicity of graph slopes. Local inverse charts therefore give zero probability of hitting the planar-null boundary.

Write \(z=y+ix\). At fixed \(x\in\operatorname{int}K\) a successful signed basis gives a vertex \(y\) of \(\{|b_j y|\le\lambda(b_j x)\}\) with \(b_i y=\sigma_i\lambda(b_i x)\) on the basis. Its contribution to \(S\) is integrated with density \(|\det B_I|/4^n\) in \(x\), by changing uniform heights to \(B_I x\). Thus for almost every \(x\) there are no extra ties and distinct successful signed bases give distinct vertices. Their simplices \(\operatorname{conv}(0,\sigma_i b_i:i\in I)\subset K^\circ\) have disjoint interiors, since every interior vector as a linear functional uniquely maximizes at the associated vertex by positivity of its coefficients. Each simplex has volume \(|\det B_I|/n!\). Integrating proves Claim 2 for polytopes. For general \(K\), take convex hulls of finite \(\delta\)-nets in \(K\) and their negatives. If \(rB_2^n\subset K\), the hulls contain \((1-\delta/r)K\) by support functions. Reversing inclusions for polars gives convergence of both volumes.

**3. A strict example.** Use rows \(e_1,\ldots,e_4,-\mathbf1\), with all cofactors equal up to a common sign. Up to common rotation take \(a_1=1\) and require each other phase within \(10^{-3}\) radians of its respective regular pentagon position. At exact positions, after removing \(8/\pi^2\), only odd powers divisible by five survive. On \(|\zeta|=1/2\) the fifth term has modulus \(1/160\), the tail at most \(5\sum_{k\ge15}2^{-k}/225<10^{-5}\), and the phase perturbation at most \(5\cdot10^{-3}\sum_{k\ge1}2^{-k}/k\le0.005\). Rouché gives five roots inside, of which exactly one is zero almost surely. There are no outside tests. The event has probability \((10^{-3}/\pi)^4\).

## Verification

First attempt. The problem has `lean_status: pending` and no paired frozen statement was found. This checks the mathematical question only. No Lean proof or external formalization was run. I rechecked the Jacobian square, zero cofactors, strict versus closed tests, and the single-basis case (empty root sum, \(S=1\), including dimension one). This argument does not classify equality or independently certify [O]'s formal files. Independent review remains open.

## Dead ends

Differentiating a single basis probability gives a real quotient of unrestricted sign. Even in the linear model, for rows \(e_1,e_2,e_1+e_2\), increasing the first radius near one with the other two fixed at one decreases the first basis's feasibility probability \(\arccos(r_1/2)/\pi\). Summing after a common change of variables is essential here. Direct differentiation at fixed radii also encounters simultaneous ties. Smoothing avoids assuming transversality, and the limit only claims a lower bound on the excess.

## References

- No prior filenames in attempts/mahler-volume-product/. Searched problems, attempts, hypotheses and lean/InfoTheory for Mahler, Hanner polytope and volume product. Only problems/mahler-volume-product.md matched.
- [O] OpenAI, [The symmetric Mahler conjecture and its equality cases](https://github.com/openai/math/blob/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf), September 22, 2026. Checked the overview, lens formulas, Stokes mass proof, power-map feasibility argument, boundary ties and simplex identity through (30). The full inequality is already claimed there. The proposed contribution is (1) and the filtered root count.
- Searched the web for symmetric Mahler 2026 Family 087, feasible bases, lens deficit, winding number, zeros and simplified proofs. Checked the [community follow-up index](https://mathcommunity.github.io/oai-math-revised/papers/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/). Assouline's linked notes were inaccessible. I found no matching root formula in the material inspected and make no priority claim.
