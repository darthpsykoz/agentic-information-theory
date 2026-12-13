---
problem: nonlinear-fiber-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-12-codex-new-r1-g.md`. That attempt claims, for a
fixed-`n` periodic continuous-distance sample SDE, that $C(P)=(B/2)\log_2P+O_n(\log\log P)$. I
re-derived each step of the lower bound (Claim 1) and of the converse (Claim 2). I found no
mathematical error that breaks either claim. Every inequality I checked holds. The surviving
theorem is the pre-log statement for that model.

Several labels need repair:
- The attempt's `type: full-solution-claim` overstates the result. It is an exact-pre-log
  `partial-result` for a finite-dimensional aliased model. The constants are not uniform in `n`.
- Claim 2 is compressed to the level of a careful `[sketch]`, not a written `[proved]` argument.
- The lower bound (Claim 1) is essentially known (Sefidgaran–Yousefi 2022, Thm. 1).

The converse at **fixed** $\gamma$ appears new. Sefidgaran–Yousefi prove the matching upper bound only
in the iterated limit $\lim_{K\to\infty}\lim_{\gamma\to\infty}$ (their Thm. 5).

**Verdict: CONFIRMED-WITH-REPAIRS** (relabel type and claims, add caveats listed below).

## Approach

1. Check that the model matches the catalog problem, and record that there is no frozen Lean statement.
2. Re-derive Claim 1 (averaging of the off-diagonal ISI terms) and test its key estimate numerically.
3. Re-derive the converse line by line: the smoothing bounds, the Fisher-information budget, the
   $\delta$-perturbation comparison, the short-interval Kerr-shear Jacobian, the comparison density and
   the final KL split.
4. Search the literature for a fixed-$\gamma$ half-pre-log converse.

## Claims

1. **[proved]** (model scope) The attempt's channel is a legitimate, explicitly stated convention in the
   sense of the problem statement, but it is not the KYK 2015 split-step model. Its features:
   - a periodic $n$-point grid with pointwise (aliased) Kerr term;
   - continuous propagation in distance, with no loss and no filters;
   - independent blocks of length $n/B$.

   The problem has `lean_status: pending`. There is no file `lean/InfoTheory/Problems/*` for it and no
   entry in `lean/STATEMENT_LOCK.json`, so no formal resolution is possible or claimed.
2. **[sketch]** (Claim 1 of the attempt, re-checked) For i.i.d. $\mathcal{CN}(0,P)$ input,
   $I(X;U(L))\ge \frac n2\log P-O(n)$ nats. All the attempt's estimates check out (details below). The
   one structural fact that makes the argument work is verified exactly. The deterministic flow
   preserves volume and $\|u\|$, so it maps isotropic Gaussians to themselves. Hence every marginal
   $U(z)$ is exactly i.i.d. $\mathcal{CN}(0,P+2\sigma^2z)$, and only marginal expectations enter Itô's
   formula. I did not check that the constant is uniform in $n$; that is not needed for the pre-log.
3. **[sketch]** (Claim 2 of the attempt, re-checked) For fixed $n$, every input with
   $E\|X\|^2\le nP$ satisfies $I(X;U(L))\le\frac n2\log P+O_n(\log\log P)$. Hence
   $C(P)=\frac B2\log_2P+O_n(\log\log P)$ bits/s in this convention. I checked every displayed
   inequality and found no error (details below). It stays at `[sketch]` because it relies on four
   routine but unwritten technical steps:
   - Lie–Trotter convergence in law for the cubic SDE;
   - transfer of the Nash and Fisher bounds through that limit;
   - a Fubini/measurability step in rotated coordinates;
   - pathwise differentiability.
4. **[proved]** (scope limits) The theorem does **not** settle the catalog question for the physical
   dispersive NLSE with fixed bandwidth over long time windows:
   - The converse constants blow up with $n$ (e.g. $2n\log(1/\delta)$, $n\log\log R$, and the Nash
     constant $\sim (cL)^{-n}$).
   - Block independence and circular aliasing are modelling choices. They remove both inter-block
     dispersion and spectral broadening, which the problem file names as the central pitfalls.
5. **[proved]** (literature correction) The problem file's "What is known" is out of date. Sefidgaran
   and Yousefi (IEEE T-IT 68(4), 2022, arXiv:2011.11341v3, Thm. 1) already give, per complex
   dimension, $\lim_{K\to\infty}C(\mathrm{SNR},K)\ge\frac12\log_2(1+\mathrm{SNR})-\frac12+o(1)$ for
   the lossless continuous-space SSFM model with dispersion. So "no scheme has been proved to achieve
   unbounded growth with … $\beta_2\neq0$" is false for that convention. I did not edit the problem
   file; that is outside this referee's write scope.
6. **[heuristic]** (novelty) The fixed-$\gamma$ half-pre-log converse for the continuous-space
   finite-$n$ model seems new. I found the matching upper bound only in these places:
   - the $\gamma\to\infty$ iterated limit (Sefidgaran–Yousefi Thm. 5: "the number of signal DoFs is
     exactly half of the input dimension");
   - the zero-dispersion case $n=1$ (Yousefi–Kschischang 2011), which the converse re-proves as a
     special case since it never uses $H$ beyond $\|H\|<\infty$.

   Yousefi's arXiv:1610.06458 gives pre-log $1/(2n)$ per dimension for **fixed** $K$. That is a
   different (discrete-space) model, so it does not conflict with this result.

## Details

### 1. Model

The attempt's model is as follows:
- $dU=(iHU+i\gamma|U|^2U)\,dz+\sigma\,dW$ on $\mathbb C^n$, with $H=F^*\mathrm{diag}(\beta_2\omega_k^2/2)F$;
- $2\sigma^2=N_0B$, input $X=U(0)$, output $U(L)$;
- the cost is $E\|X\|^2\le nP$ per block;
- $C(P)=\frac{B}{n\log2}\sup I(X;U(L))$.

This is exactly the $K\to\infty$ limit of the lossless Sefidgaran–Yousefi SSFM model at fixed $n$. In
their model the Kerr step already contains the noise, $\Phi_{i,\ell}=\gamma\mu\sum_r|V_{i,\ell}+W_{i,\ell}(r)|^2$.

The coding-theorem reduction is standard. The capacity-cost function is concave by time sharing, so
the per-letter bound transfers to blocks with an average cost.

Normalisation: the answer is ½ per complex sample (nats → bits via $\log 2$). That gives $(n/2)\log P$
per block of $n/B$ seconds, so pre-log $B/2$ in bits/s. This is consistent with Sefidgaran–Yousefi's
$\frac1n I$ normalisation and with the zero-dispersion value.

### 2. Claim 1 re-derivation

- **Kerr generator.** Put $V=U/\sqrt P$ and $T=\bar V_jV_k$. Kerr gives
  $dT=i\gamma P(q_k-q_j)T\,dz$ and leaves $q$ unchanged. So
  $L_{\rm Kerr}G=i\gamma P\,Td^2/(d^2+a^2)$ for $G=Td/(d^2+a^2)$. Correct.
- **Order of each term, with $a=P^{-1/2}$.** Write $\phi(d)=d/(d^2+a^2)$.
  - The remainder $T a^2/(d^2+a^2)$ costs $\int a^2/(d^2+a^2)\,dd=\pi a$.
  - The endpoints cost $\int|\phi|e^{-c|d|}\sim\log(1/a)$.
  - The linear drift costs $\int(a+|d|)^{-2}\sim a^{-1}$.
  - The Itô term costs $P^{-1}\int(a+|d|)^{-3}\sim P^{-1}a^{-2}$.
  - The martingale costs $\sqrt{P^{-1}a^{-3}}$.

  After dividing by $\gamma P$, all of these are $O(a)$. The density of $d=q_k-q_j$ is bounded by
  $Ce^{-c|d|}$ because $q_j,q_k$ are independent exponentials with mean in $[1,1+2\sigma^2L/P]$.
- **Exact Gaussian marginals.** These follow because the pushforward of a radial density under a
  volume- and norm-preserving map is the same radial density, and heat flow keeps it isotropic Gaussian.
- **Bound on the power vector.** In $dq_j$, the diagonal and Kerr parts vanish and the off-diagonal
  part is $-2\,\mathrm{Im}\sum_{k\ne j}H_{jk}T_{jk}$. The row sums of $|H|$ are bounded because the
  periodic $x^2$ has absolutely summable Fourier coefficients and aliasing is exact for a continuous
  periodic function. So $E|q_j(L)-q_j(0)|\le Ca$.
- **Information.** By data processing, $I(X;U(L))\ge I(q(0);q(L))\ge n-\sum_j[\log(2Ca)+1]=-n\log(2Ca)$,
  using a Laplace cross-entropy for $h(q(0)\mid q(L))$. This equals $\frac n2\log P-O(n)$. Correct.

This is the direct-SDE counterpart of Sefidgaran–Yousefi Thm. 1, which works in the order
$\lim_{\rm SNR}\lim_K$ and through a fading-channel limit. Claim 1 avoids interchanging capacity and
$K\to\infty$, which is a modest technical improvement. Novelty is low.

### 3. Claim 2 re-derivation (the converse)

**(a) Smoothing.**
- The Hamiltonian flow preserves $A=\int p^2$ and differential entropy.
- Under heat flow, $A'=-\sigma^2\int|\nabla p|^2$. Nash's inequality in $2n$ real dimensions gives
  $\int|\nabla p|^2\ge cA^{1+1/n}$, so $A(z)\le Cz^{-n}$ uniformly in the starting point.
- $h\ge-\log A$ by Jensen.
- de Bruijn gives the entropy increase rate $\sigma^2J/2$, and $J$ decreases under Gaussian
  convolution (Stam). Summing right-endpoint values bounds $\int_D E\,J(p_z^X)\,dz$ by
  $(2/\sigma^2)[h(U(3L/4)\mid X)+\log C]\le C\log P$.
- Both $A$ and $J$ are weakly l.s.c.; for $J$ use the variational formula
  $J=\sup_f\int(2\,\mathrm{div}f-|f|^2)\,dp$, which I checked by completing the square. So the bounds
  pass to the limit by Fatou.

Every step is sound. None is written out in full.

**(b) The $\delta$-perturbation comparison.**
- The translation bound is $\|p(\cdot-u)-p\|_1\le|u|\int|\nabla p|\le|u|\sqrt{J}$.
- Compare first at $t$ alone, then at $s$; the $s$ comparison uses TV contraction of the Markov kernel
  $s\to t$.
- The resulting expected TV is $\le\sqrt{2n}\,\delta\sqrt{C\log P}=O((\log P)^{-3/2})$.
- A good $s$ with both $E\,J(p_s^X)$ and $E\,J(p_{s+\tau}^X)$ of order $O(\log P)$ exists by
  Markov's inequality on a positive-measure set.

Correct.

**(c) The rotating-frame representation.** $U=D_\phi v$ with $\phi_j=\gamma\int|v_j|^2$ gives
$dv=iD_\phi^*HD_\phi v\,dz+\sigma D_\phi^*dB$. There is no Itô correction because $\phi$ has finite
variation, and $W'=\int D_\phi^*dB$ is a Brownian motion. For each fixed $u$, the process built from a
fixed $W'$ has the correct conditional law. So the joint law of $(u,U(\tau))$ is right even though the
"physical" noise depends on $u$. I checked this point specifically; it is valid.

**(d) Short-interval Jacobian.** Take $\tau=c/R$, $R=\sqrt P\log P$, $\|w\|\le R$ and $\sup\|\sigma W'\|\le1$.
- $\|\dot\phi\|\le C\tau R\|\dot v\|=Cc\|\dot v\|$, so $\dot v=E+O(\tau+c^2)$.
- $\dot\phi_j(\tau)=2\gamma\tau[r_je_j+O(1+r_j(\tau+c^2))]$.
- The angle drift over the box is $\le2\gamma c\cdot O(\delta)$.
- Dividing the tangential projection by $2\gamma\tau r_j^2\ge2\gamma c$ (since $r_j^2\ge R$) gives
  $D_b(F/2\gamma\tau r^2)=I+O(c+\delta+\tau/c+R^{-1/2})$ entrywise. The size of $S$ is at most $n$,
  so choosing $c=c(n,\gamma,H)$ small and then $P$ large gives operator norm $\le1/2$.
- That gives injectivity (by integrating along segments of the convex box) and
  $|\det|\ge2^{-|S|}$, so the preimage volume of the window is $\le2^{|S|}\prod_j C\delta/(\gamma\tau r_j^2)$.

**(e) Density bound.**
- The resulting bound is
  $p(y\mid w,W')\le(2\delta)^{-2n}\Pr_u(\cdot)\le C\delta^{-2n}\prod_{j\in S}R/r_j^2$.
- It converts to $\prod_j R/(R+|y_j|^2)$ with constant 4 per coordinate:
  - for $j\in S$, use $R+|y_j|^2\le4r_j^2$;
  - for $j\notin S$, use $R/(R+|y_j|^2)\ge1/4$.
- The bound does not depend on $(w,W')$, so it survives mixing.
- Each factor of $Q$ normalises to $\pi\log(1+4R)$, so
  $\log M=n\log R+2n\log(1/\delta)+n\log\log R+O_n(1)=\frac n2\log P+O(n\log\log P)$.

**(f) KL split.**
- $I(X;U(t))\le E\,D(p_t^X\|Q)$ (golden formula).
- The pieces are:
  - $(a+b)\log(a+b)\le a\log a+b\log b+(a+b)\log2$;
  - $g'\le MQ$;
  - $f\log f\le f\log^+p\le p^2$;
  - $-\log Q\le\log2+n\log(\pi P)+\|y\|^2/P$.
- The remainder mass is $m\le\mathrm{TV}+\Pr(\text{bad})=O((\log P)^{-3/2})$. This is smaller than the
  attempt's stated $O(1/\log P)$, and either suffices since $m\,n\log P=O(1)$.
- Data processing $t\to L$ finishes the proof.

**Hostile checks that came back clean.**
- Inputs concentrated near the origin: small coordinates are charged $\log(R/\delta^2)\approx\frac12\log P$
  each, so they do not beat the bound.
- Inputs with heavy tails within the power budget: $\Pr(\|w\|>R)\le n/(\log P)^2$ by Markov.
- Dependence on $\beta_2$: none. The converse uses only $\|H\|<\infty$, so it also covers
  $\beta_2=0$ (consistent with Yousefi–Kschischang).
- Order of constants: $c$ is chosen depending on $n,\gamma,\|H\|$ before $P\to\infty$. Correct.

**Repairs requested.**
- (R1) Change `type: full-solution-claim` to `partial-result`.
- (R2) Relabel Claim 2 (and Claim 1, whose $e^{-c|d|}$ majorant step is only asserted) as `[sketch]`
  until a full write-up exists.
- (R3) State in the Summary that the constants are non-uniform in $n$, and that the result
  determines the pre-log only up to $O_n(\log\log P)$, not $C(P)$ to $o(1)$.
- (R4) Cite Sefidgaran–Yousefi Thm. 5 explicitly as the closest prior converse ($\gamma\to\infty$
  limit). Without it, the novelty claim looks larger than it is.

### 4. Novelty search (where I looked)

- Sefidgaran–Yousefi arXiv:2011.11341v3 full text: Abstract, §IV Thm. 1, §V Thms. 2, 4, 5, 6, §VIII
  Conclusion. The only exact ½-pre-log statement is Thm. 5 ($\lim_K\lim_{\gamma\to\infty}$), and the
  conclusion lists no fixed-$\gamma$ upper bound. I also checked the ITW 2020 version listing ("On the
  Capacity of the Continuous-Space SSFM Model of Optical Fiber"), which shows lower bounds only.
- Kazakopoulos–Moustakas arXiv:2502.17702 (Phys. Rev. E 113, 014112, 2026), abstract: a low-noise
  spectral-efficiency expression, not a converse.
- Web searches (2026-12-12):
  - "upper bound capacity continuous-space split-step Fourier model optical fiber pre-log 1/2
    converse" (extended mode);
  - "stochastic nonlinear Schrödinger capacity upper bound pre-log dispersion converse half"
    (extended mode);
  - "Yousefi continuous-space SSFM capacity upper bound degrees of freedom".

  These surfaced only the following, none of which is a fixed-$\gamma$ dispersive ½-pre-log converse:
  - YKK arXiv:1502.06455 and KYK arXiv:1503.07652 ($\log(1+\mathrm{SNR})$);
  - Yousefi arXiv:1610.06458 (fixed-$K$ discrete model);
  - Keykhosravi et al. arXiv:1708.03102 (zero-dispersion simplified models);
  - Kamran arXiv:1512.01843.
- Caveat: I did not run a forward-citation search in Scholar or IEEE Xplore, and post-2024 work could
  exist that this search missed.

## Verification

- Numerical check of Claim 1's key estimate, using
  `attempts/nonlinear-fiber-capacity/code/referee_amplitude_drift.py`.
  - Setup: $n=3$, symbol $k^2$, $\gamma=1$, $\sigma^2=1/2$ per real component, $L=1$. Strang
    splitting with exact Kerr rotation, $h=\min(0.02/(\gamma P),10^{-3})$. 4000 paths, seed 1,
    runtime about 30 s.
  - Results for $E|q_j(L)-q_j(0)|\cdot\sqrt P$:

    | $\gamma$ | $P=10$ | $P=40$ | $P=160$ | $P=640$ |
    |---|---|---|---|---|
    | 1 | 1.15 | 1.10 | 1.04 | 1.02 |
    | 0 (pure dispersion) | 1.74 | 2.98 | 5.71 | 11.29 |

  - With $\gamma=1$ the scaled value is flat, so $E|q_j(L)-q_j(0)|=\Theta(P^{-1/2})$ as Claim 1
    predicts. With $\gamma=0$, $E|q_j(L)-q_j(0)|\approx0.45$ does not decay. So Kerr averaging, not
    noise smallness, is what preserves the amplitudes.
  - This supports the mechanism only. It is a discretised simulation, and it says nothing about the
    converse.
- The converse was checked by hand (§3 above). There is no numerical or formal check; Lean is not
  applicable (no frozen statement, and no SDE or Fisher-information infrastructure).
- Referee: claude-opus-5-5, 2026-12-12, fresh context.

## Dead ends

- **Looking for an input that defeats the converse.** I tried three candidates; each is controlled:
  - Small-amplitude coordinates are charged a disk of area $\sim R$, worth $\tfrac12\log P$.
  - Mass at radius $\gg R$ is excluded by Markov at cost $O((\log P)^{-2})$ in mass, and that mass is
    then charged $\le n\log P$ via the Gaussian half of $Q$.
  - Near-resonant pairs $|U_j|\approx|U_k|$ enter only Claim 1's lower bound, through the
    regularisation $a$. They do not enter the converse, which uses single-coordinate shear.
- **Checking whether the rotating-frame trick conditions incorrectly on noise.** It does not (§3c).
- **Checking whether Yousefi 1610.06458's 1-DoF result contradicts the claim.** It does not. That
  result is for fixed $K$, where each segment applies a finite dispersion step after an
  $O(\gamma P)$ phase. In the continuous-distance limit the ISI averages out instead.

## References

- Prior attempt refereed: `attempts/nonlinear-fiber-capacity/2026-12-12-codex-new-r1-g.md`.
- M. Sefidgaran and M. I. Yousefi, "Lower bound on the capacity of the continuous-space SSFM model of
  optical fiber," *IEEE Trans. Inf. Theory*, vol. 68, no. 4, pp. 2460–2478, 2022,
  doi:10.1109/TIT.2021.3139179. Read: arXiv:2011.11341v3 (26 Sep 2021), Thms. 1 and 5, §III-C,
  §VIII. https://arxiv.org/abs/2011.11341
- M. I. Yousefi, "The asymptotic capacity of the optical fiber," arXiv:1610.06458 (abstract and
  Sefidgaran–Yousefi's restatement, eq. (2)).
- M. I. Yousefi, G. Kramer, F. R. Kschischang, "Upper bound on the capacity of the nonlinear
  Schrödinger channel," arXiv:1502.06455.
- G. Kramer, M. I. Yousefi, F. R. Kschischang, "Upper bound on the capacity of a cascade of nonlinear
  and noisy channels," arXiv:1503.07652.
- M. I. Yousefi and F. R. Kschischang, "On the per-sample capacity of nondispersive optical fibers,"
  *IEEE Trans. Inf. Theory*, 2011 (as cited in the problem file; not re-read).
- K. Keykhosravi et al., "Bounds on the per-sample capacity of zero-dispersion simplified fiber-optical
  channel models," arXiv:1708.03102 (search hit; abstract only).
- P. Kazakopoulos and A. L. Moustakas, arXiv:2502.17702, Phys. Rev. E 113, 014112 (2026) (abstract only).
