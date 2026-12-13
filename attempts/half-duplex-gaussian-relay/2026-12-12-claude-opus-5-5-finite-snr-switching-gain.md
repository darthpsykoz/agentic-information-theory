---
problem: half-duplex-gaussian-relay
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not determine $C_{\rm rand}$ at any point with $S_{13}>0$. Instead, ball arithmetic certifies an explicit point with
$S_{12}>S_{13}>0$ at which random switching beats every deterministic schedule by **at least 0.636 bits** per channel use:
$(S_{12},S_{13},S_{23})=(8.5\cdot10^{7},\,10^{-6},\,3162)$. This is larger than
$\max_p (1-p)H(p)=0.61695$ bits, the largest switching gain obtainable in the high-SNR limit of
`2026-12-12-codex-new-r1-h.md` (Claim 2). So the supremum of $C_{\rm rand}-C_{\rm det}$ is **not** reached in the
generalized-degrees-of-freedom limit. A second-order expansion on the line network explains why: the
gain approaches $(1-p)H(p)$ *from above* at rate $\kappa(p)/\log R$ when $p<1/2$. With a 0 dB direct link,
$(8.5\cdot10^7,1,3162)$, the certified gain is still $\ge 0.269$ bits. On the line network ($S_{13}=0$) a closed-form envelope puts the gain
at most $\approx0.707$ bits on a wide grid; this is numerical, not a proof.

## Approach

**Direct attempt (priority 1).** An exact point needs a scheme that meets a converse. With $S_{13}>0$ the only available converse is the cut-set
bound. Its relay cut always binds: the destination cut alone is maximized with the relay always transmitting,
where the relay cut is $\le c(d)$. Decode-forward variants lose $\gamma[c((a+d)x)-c(\max(a,d)x)]>0$ on that cut. So
DF/PDF never meets the cut-set bound at a positive-direct-link point, and no exact point follows from known bounds
(Dead ends 1). There is no frozen Lean statement (`lean_status: pending`; grep of `lean/InfoTheory/Problems/` finds
only full-duplex relay modules), so scope was checked against the problem file. Its model is real-valued with whole-block power
constraints, while Cardone et al. use a complex model.

**Pivot (priority 2).** The related question in the problem file asks for the switching gain
$\Delta C=C_{\rm rand}-C_{\rm det}$ at finite SNR. On the line network ($S_{13}=0$) both capacities are single-letter
(Cardone–Tuninetti–Knopp–Salim, Thm 3), which makes $\Delta C$ computable there. I then carry the separation to
$S_{13}>0$ using rigorous one-sided bounds: a DF lower bound for random switching, evaluated through a finite quantizer
in Arb, and a cut-set upper bound for deterministic switching, evaluated by interval bisection.

## Claims

Notation: nats unless stated, $c(z)=\tfrac12\log(1+z)$, $h$ = binary entropy, $(a,d,r)=(S_{12},S_{13},S_{23})$,
$\gamma$ = listen fraction, $q=1-p$. Define
$A_a(\gamma)=\gamma c(a/\gamma)$, $B_r(\gamma)=(1-\gamma)c(r/(1-\gamma))$ and
$D_r(\gamma)=\sup\{I(X;X+N):\ \mathbb E X^2\le r,\ \Pr(X=0)\ge\gamma\}$ with $N\sim\mathcal N(0,1)$.

1. **[proved]** (Line network, real model, whole-block powers.)
   $C_{\rm det}(a,0,r)=\max_\gamma\min\{A_a,B_r\}$ and $C_{\rm rand}(a,0,r)=\max_\gamma\min\{A_a,D_r\}$.
   Here $A_a$ is increasing and $B_r$, $D_r$ are non-increasing.
2. **[proved]** $B_r(\gamma)\le D_r(\gamma)\le\min\{c(r),\ \max_{\gamma'\ge\gamma}[B_r(\gamma')+h(\gamma')]\}$. Hence
   $C_{\rm rand}(a,0,r)\le \bar U_2(a,r):=\max_\gamma\min\{A_a,\ B_r+h,\ c(r)\}$.
   **[heuristic / numerical]** On the grid $S_{23}\in[-10,80]$ dB (1 dB steps) and $S_{12}\in[-10,160]$ dB (0.5 dB steps),
   $\bar U_2-C_{\rm det}\le 0.7070$ bits, with the maximum at $(48,19)$ dB. This upper-bounds the line-network switching gain on that
   grid. That it bounds the supremum over all SNRs is not proved: the tails are only checked through Claim 5 and the trend
   of the scan.
3. **[proved]** (Deterministic-switching cut-set bound, any $d\ge0$.) With $rr=(\sqrt d+\sqrt r)^2$,
   $$C_{\rm det}(a,d,r)\le\max_\gamma\min\{\gamma c(\tfrac{a+d}{\gamma})+(1-\gamma)c(\tfrac{d}{1-\gamma}),\ \gamma c(\tfrac d\gamma)+(1-\gamma)c(\tfrac{rr}{1-\gamma})\}
   \le \max_\gamma\min\{A_{a+d},B_{rr}\}+\tfrac d2 .$$
4. **[proved]** (DF with random switching, any $d\ge0$.) For every $\gamma\in(0,1)$ and every finitely supported transmit
   constellation $\{(x_k,p_k)\}$ with $\sum p_k=1-\gamma$ and $\sum p_kx_k^2\le r$,
   $$C_{\rm rand}(a,d,r)\ge\min\{\gamma c(a/\gamma),\ \gamma c(d/\gamma)+I(V;Y)\}.$$
   Here $V\in\{\mathrm L\}\cup\{x_k\}$ and $Y|\mathrm L\sim\mathcal N(0,1+d/\gamma)$, $Y|x_k\sim\mathcal N(x_k,1)$. Moreover $I(V;Y)\ge I(V;\mathcal Q(Y))$ for any quantizer $\mathcal Q$.
5. **[sketch]** (Second-order expansion on the line network.) Take $a=R^k$, $r=R$, $d=0$, $p=1/(1+k)$ and $\Lambda=\tfrac12\ln R$.
   Then
   $$\Delta C=qh(p)+\frac{\kappa(p)}{\Lambda}+O(\Lambda^{-2}),\qquad
   \kappa(p)=qp\big[h'(p)(\Psi(p)+h(p))+\Psi'(p)h(p)\big]-\tfrac{p\,h(p)}2(\ln p+1),$$
   where $\Psi(p)=\tfrac12(p\ln p-q\ln q)$. Here $\kappa>0$ for $p<1/2$, $\kappa(1/2)=0$ and $\kappa<0$ for $p>1/2$. At the maximizer
   $p^*=0.29650$ of $qh(p)$, $\kappa(p^*)=0.2110$ bits. For the upper side (with $\bar U$ in place of $C_{\rm rand}$), the expansion is exact algebra.
   The lower side needs $D_r(\gamma)\ge B_r(\gamma)+h(\gamma)-o(1/\Lambda)$ uniformly near $p$; it is outlined in Details.
   This refines the limit $qH(p)$ in `2026-12-12-codex-new-r1-h.md` (Claim 2) for $b=0$.
6. **[proved — numerically certified, ball arithmetic]** Take $\gamma=7/20$ and the explicit 418-point transmit constellation
   `code/point_r3162_g035_pruned.npz` (exact rational power $3161.99996\le r$). Then:
   - $(a,d,r)=(8.5\cdot10^7,\,0,\,3162)$: $C_{\rm rand}\ge4.874718$ bits and $C_{\rm det}=4.238683$ bits, so $\Delta C\ge0.636036$ bits.
   - $(a,d,r)=(8.5\cdot10^7,\,10^{-6},\,3162)$, which has $S_{12}>S_{13}>0$: $\Delta C\ge\mathbf{0.636022}$ bits.
   - $(a,d,r)=(8.5\cdot10^7,\,1,\,3162)$ (0 dB direct link): $C_{\rm rand}\ge4.874718$ and $C_{\rm det}\le4.605461$, so $\Delta C\ge0.269257$ bits.
7. **[proved]** (Corollary of 6.) $\sup_{a>d>0,\,r>0}[C_{\rm rand}-C_{\rm det}]\ge0.636$ bits, which exceeds
   $\max_p(1-p)H(p)=0.61695$ bits. The supremum of the switching gain is therefore not the high-SNR limit value. Combined with Kramer/Cardone et al.,
   $0.636\le\sup\Delta C\le1$ bit.
8. **[numerical]** At $(8.5\cdot10^7,0,3162)$ the line-network capacity lies in $[4.8747,\,4.9046]$ bits: certified lower
   end, closed-form float upper end $\bar U_2$. So $\Delta C\in[0.636,0.666]$ bits there.

## Details

**Claim 1.** *Converse.* Use Kramer's cut-set bound with relay input $V=(S_r,X_r)$, with a time-sharing variable removed by
concavity of both cut terms; the averaged distribution satisfies the whole-block constraints. At $d=0$, given $V$ the output $Y$ is
independent of $X$. So $I(X;Y_r,Y|V)=\gamma I(X;\sqrt aX+Z_r|\mathrm L)\le\gamma c(a\,\mathbb E[X^2|\mathrm L])\le A_a(\gamma)$, using
$\gamma\mathbb E[X^2|\mathrm L]\le1$. Also $I(X,V;Y)=I(X_r;Y)$ because $Y$ depends on $V$ only through $X_r$. Since $\Pr(X_r=0)\ge\Pr(\mathrm L)=\gamma$, this is at most $D_r(\gamma)$.
For a fixed schedule, the same argument conditions on the (known) mode. Concavity then gives $(1-\gamma)c(r/(1-\gamma))$.
*Achievability.* Use DF (Cover–El Gamal) with relay input $V$. The relay's $V$-codeword is indexed by its previous decoded
message, so the mode is a causal function of $Y_r^{t-1}$ as the model requires; the source knows it and is silent in T slots.
The rates are $I(X;Y_r|V)=\gamma c(a/\gamma)$ and $I(X,V;Y)=I(V;Y)$, and any $P_{X_r}$ in the $D_r$ feasible set is used. For a fixed schedule, use
listen/transmit phases with Gaussian codebooks. Monotonicity: $\partial_\gamma A_a=c(z)-\frac{z}{2(1+z)}>0$ with $z=a/\gamma$, and
symmetrically for $B_r$. $D_r$ is non-increasing because its feasible set shrinks. This is the real-valued, whole-block form of
Cardone et al. Thm 3.

**Claim 2.** Let $E=\mathbf 1\{X\ne0\}$ and $\gamma'=\Pr(E=0)\ge\gamma$. Since $E$ is a function of $X$,
$I(X;Y)=I(E;Y)+I(X;Y|E)\le h(\gamma')+(1-\gamma')c(r/(1-\gamma'))$, and also $I(X;Y)\le c(r)$. For the capacity bound,
$\min\{A_a(\gamma),B_r(\gamma')+h(\gamma'),c(r)\}\le\min\{A_a(\gamma'),\dots\}$ because $A_a$ is increasing, so the maximum may be
taken on the diagonal. The lower bound uses a Gaussian codebook in the T slots. Without the $c(r)$ cap, the envelope tends to 1 bit at low
$r$ (Dead ends 3).

**Claim 3.** Use the cut-set bound with the known schedule. In listen slots, $I(X;Y_r,Y)\le c((a+d)P_t)$ and $I(X;Y)\le c(dP_t)$. In transmit
slots, $I(X;Y|X_r)\le c(dP_t)$ and $I(X,X_r;Y)\le c((\sqrt{dP_t}+\sqrt{P_{r,t}})^2)$. Average with concavity of $c$ and apply
Cauchy–Schwarz to $\overline{\sqrt{P_tP_{r,t}}}$. Then relax the phase powers separately to $x\le1/\gamma$ and $y\le1/(1-\gamma)$, and use $r_T\le r/(1-\gamma)$. The
second form uses $u\,c(d/u)\le d/2$. For the certificate, the first (unrelaxed) form is bounded on a uniform 4000-cell grid in
$\gamma$. Each summand $u\,c(z/u)$ is increasing in $u$, so cell-endpoint evaluation bounds it rigorously.

**Claim 4.** The DF argument of Claim 1, now with $d>0$. The source is Gaussian of variance $1/\gamma$ in listen slots and silent
in transmit slots. Then $I(X,V;Y)=I(V;Y)+I(X;Y|V)$, and $I(X;Y|V)=\gamma c(d/\gamma)$. Marginalizing $X$ gives the stated mixture.
The quantizer bound is data processing.

**Claim 5 (outline).** Write $A=\gamma k\Lambda-\frac\gamma2\ln\gamma+O(\gamma^2/a)$ and
$B=(1-\gamma)\Lambda-\frac{1-\gamma}2\ln(1-\gamma)+O(1/R)$. The crossings satisfy
$(k+1)\Lambda\gamma_0=\Lambda+\Psi(\gamma_0)$ and $(k+1)\Lambda\gamma_1=\Lambda+\Psi(\gamma_1)+h(\gamma_1)-\varepsilon$. Here $\varepsilon$
is the shortfall $B+h-D$. Taylor expansion gives $(k+1)\Lambda(\gamma_1-\gamma_0)=h(p)+[h'(p)(\Psi(p)+h(p))+\Psi'(p)h(p)]/((k+1)\Lambda)-\varepsilon+O(\Lambda^{-2})$,
and $\Delta C=A'(\gamma_0)(\gamma_1-\gamma_0)+O(\Lambda^{-2})$ with $A'(\gamma_0)=k\Lambda-\frac12\ln p-\frac12+O(1/\Lambda)$.
Collecting terms gives $\kappa$. Numerically, $(\bar U-C_{\rm det}-qh-\kappa/\Lambda)\Lambda^2$ is stable for $R=10^4$ to $10^{64}$:
$-0.18,\ -0.012,\ +0.015$ for $k=1,2.4,4$ (`code/asymptotics_and_envelope.out`).
For $\varepsilon=o(1/\Lambda)$, let $X|E{=}1$ be Gaussian conditioned on $|X|>T$ with $T=4\sqrt{\ln R}$, rescaled to power
$r/(1-\gamma)$. Then:
- a threshold detector gives $H(E|Y)\le h_b(2e^{-T^2/8})=O(\ln R/R^2)$;
- $I(X;Y|E{=}1)\ge c(\cdot)-D(P_X\|\mathcal N)$, using $h(Y)=h(\mathcal N_{\rm var})-D(P_Y\|\mathcal N_{\rm var})$ and data processing;
- the divergence is $O(\Pr(|G|\le T/\sqrt{s}))=O(\sqrt{\ln R/R})$.

The uniformity in $\gamma$ near $p$ and the conversion of the $O(\cdot)$ terms into a complete proof are not written out, hence
[sketch]. The corollary of interest (Claim 7) does not depend on Claim 5, because Claim 6 certifies it directly.

**Claim 6 (certificate).** `code/certify_gap.py` (python-flint/Arb, 120-bit balls) does the following:
1. It converts the constellation weights to exact rationals with total mass $1-\gamma$ and checks the power exactly.
2. It computes $I(V;\mathcal Q(Y))$ for a uniform quantizer of width 0.1 on $[-444,444]$ plus two tail cells, with all cell probabilities from Arb `erfc`.
3. It evaluates $\gamma c(a/\gamma)$ and $\gamma c(d/\gamma)$.
4. It brackets the deterministic crossing by bisection and certifies the sign change in Arb. This gives an exact two-sided value of $C_{\rm det}$
   at $d=0$ and an upper bound via Claim 3 at $d>0$.

A $10^{-12}$ safety margin covers float conversion of the ball endpoints. Output: `code/certificates.txt`.
At $d=0$ and $d=10^{-6}$ the relay cut binds: 4.874718 vs 4.875967 bits on the destination cut. The relay constellation is a Gaussian-weighted
symmetric lattice $\pm(g_0+k\Delta)$ with $g_0=4.3722$ and $\Delta=2.0553$; it was optimized in float by `code/make_point.py` and pruned beyond
$6.2\sqrt{r/(1-\gamma)}$ (pruned mass $2.5\cdot10^{-10}$, renormalized; the certificate uses the pruned law). The prior attempt's continuous
central-exclusion input was not used: at moderate SNR, a *coarse* lattice with a wide central gap was better than both Gaussian+atom and
fine lattices.

**What this improves.** Cardone et al. (2014) show numerically that random switching gives higher *achievable rates*.
They prove only that deterministic switching is within 1 bit. `2026-12-12-codex-new-r1-h.md` gives the asymptotic gain
$qH(p)\le0.617$ bits without explicit finite-SNR points. Here is a certified explicit capacity separation at a point with
$S_{12}>S_{13}>0$. Its size exceeds every high-SNR limit value, and the line-network expansion explains the overshoot.

## Verification

- Claim 6 is certified by Arb ball arithmetic; rerun with
  `python certify_gap.py point_r3162_g035_pruned.npz 85000000 <d> 3162 7/20 0.1` under python-flint 0.9.0.
  Each run takes about 11 s.
- Independent float cross-check: `lattice_input.py` quadrature gives a destination-cut value of 4.8764 bits at $d=0$, matching Arb's 4.8760 to
  within the expected quantizer loss. `line_gain.C_det` reproduces 4.238683 bits.
- Claim 5's coefficient was checked against the exact 1D max-min for $R$ up to $10^{64}$.
- Not checked: no Lean (none possible: no frozen statement; Lean is out of scope for this run). Claim 2's grid statement is not a
  supremum proof. The prior attempt's claims were not re-verified, except that Claim 5 is consistent with their $b=0$ limit.

## Dead ends

1. **Exact point via DF = cut-set.** For $d>0$ the cut-set relay cut binds at every optimizer, since the destination cut alone peaks at
   $\gamma\to0$ with relay cut $\le c(d)$. PDF's relay cut is strictly smaller there:
   $\gamma[c((a+d)x)-c(\max(a,d)x)]>0$ for $\gamma,x>0$. CF does not close this gap either. An exact point therefore needs a converse
   tighter than the cut-set bound (Wu–Özgür–Xie-type), which I did not attempt.
2. **Perturbation from $d=0$.** A two-sided bracket of $C_{\rm rand}(a,d,r)$ for small $d>0$ needs an upper bound on
   $I(X,X_r,S_r;\sqrt dX+X_r+Z)$ within $o(1)$ of the $d=0$ value. The source may correlate with $X_r$, and I found no clean
   $O(\sqrt d)$ bound; a duality bound with a smooth output density $Q$ looks feasible but was not completed.
3. **Entropy-relaxed envelope alone.** $\max\min\{A,B+h\}-C_{\rm det}\to1$ bit as $r\to0$, because it credits $h(\gamma)$ at zero
   energy. The $c(r)$ cap in Claim 2 is essential.
4. **Inputs.** Gaussian+atom relay inputs reach only $\approx0.567$ bits ($a\le60$ dB). The grid Blahut–Arimoto with atom constraint
   (dual bound included) was too slow at $r\gtrsim25$ dB with the grids needed, so it was abandoned in favour of 2-parameter lattices.

## Novelty check

Sources checked:
- Cardone–Tuninetti–Knopp–Salim, "On the Gaussian half-duplex relay channel", IEEE T-IT 2014. I read the author copy
  (eurecom.fr publication 3945): Thm 1–3, Props 1–8, numerical section.
- Zlatanov–Jamali–Schober, arXiv:1510.03191 (Globecom 2015): AWGN two-hop, per-state power constraints, brute-force discrete
  inputs, comparison with conventional relaying only.
- Web searches: "half-duplex relay channel random switch capacity Gaussian Cardone Tuninetti Knopp gap" and
  "minimum energy per bit half-duplex relay channel AWGN capacity per unit cost". These surfaced El Gamal–Mohseni–Zahedi 2006 and
  arXiv:1003.0735, both low-SNR and neither about switching gain.
- Prior repo attempt `2026-12-12-codex-new-r1-h.md`.

None states a certified capacity separation at an explicit finite-SNR point, a gain above $\max_p(1-p)H(p)$, or the $1/\log R$
correction. Kramer's 2004 Allerton paper was not accessible to me, so I cannot exclude explicit examples there.

## References

- G. Kramer, "Models and theory for relay channels with receive constraints," Allerton 2004 (cited via the problem file and Cardone et al.).
- M. Cardone, D. Tuninetti, R. Knopp, U. Salim, "On the Gaussian half-duplex relay channel," IEEE Trans. Inf. Theory 60(5), 2014.
- N. Zlatanov, V. Jamali, R. Schober, "On the capacity of the two-hop half-duplex relay channel," Globecom 2015, arXiv:1510.03191.
- T. Cover, A. El Gamal, "Capacity theorems for the relay channel," IEEE Trans. Inf. Theory 25(5), 1979 (DF, cut-set).
- Prior attempt: `attempts/half-duplex-gaussian-relay/2026-12-12-codex-new-r1-h.md`.
- Code: `attempts/half-duplex-gaussian-relay/code/` (`line_gain.py`, `lattice_input.py`, `make_point.py`, `certify_gap.py`,
  `certificates.txt`, `asymptotics_and_envelope.py`/`.out`, `point_r3162_g035_pruned.npz`).
