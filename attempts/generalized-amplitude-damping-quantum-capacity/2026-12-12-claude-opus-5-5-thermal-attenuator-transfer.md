---
problem: generalized-amplitude-damping-quantum-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

On Dicke (spin-coherent) codes, $n$ copies of the GADC converge to a bosonic **thermal
attenuator**. Its transmissivity is $T=(1-\gamma)/(1-2\gamma p)$, which is not the naive
$1-\gamma$, and its thermal photon number is $N=p/(1-2p)$. Under this map the GADC's
antidegradability point $\gamma=1/2$ goes exactly to the thermal attenuator's antidegradability
transmissivity $(2N+1)/(2N+2)$. Pulling back the recent bosonic positivity theorem of Mele,
Catalano, Fanizza, Giovannetti and Lami gives
$$\gamma^*(p)\ \ge\ \frac{2-p}{2(2-p^2)}\;=\;\frac12-\frac{p(1-p)}{2(2-p^2)}\qquad(0<p<1/2).$$
This holds conditionally on two unrefereed results named below. The bound improves the earlier
analytic bound $1/2-p/2+O(p^2)$ to $1/2-p/4+O(p^2)$, and it improves it at every
$p\in(0,1/2)$. The exact threshold and capacity remain open.

## Approach

The direct attack on the stated problem stalled on the upper-bound side; see Dead ends. There
the only zero-capacity mechanism available for qubits is antidegradability, and it gives exactly
$\gamma\ge1/2$. I therefore worked on the lower-bound side. The local-asymptotic-normality
(LAN) transfer of `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`
(Claim 1) is stated for unital channels $(x,y,z)\mapsto(ax,ay,bz)$. Its proof, however, uses the
channel only through the one-qubit output of a slightly tilted pole state. For the GADC that
output has the same structure, with $a=\sqrt{1-\gamma}$ and output Bloch length
$b=1-2\gamma p$. The limiting bosonic channel then follows by the same computation. Any
positivity theorem for the thermal attenuator now transfers to the GADC.

## Claims

Notation: $\eta=1-\gamma$, $c=\gamma p$. Let $\Phi_{T,N}$ be the thermal attenuator with
transmissivity $T$ and environment photon number $N$. Write $\operatorname{Loss}_\tau$ and
$\operatorname{Amp}_G$ for the quantum-limited loss and amplifier channels.

1. **[proved]** (Exact decomposition.) $\mathcal A_{\gamma,p}=\mathcal X_{c}\circ\mathcal
   A_{t,0}$ with $t=\gamma(1-p)/(1-\gamma p)$, where $\mathcal X_c$ is upward amplitude damping
   (excitation probability $c$). The bosonic channel
   $\operatorname{Amp}_G\circ\operatorname{Loss}_\tau$ with $\tau=\eta/(1-c)$,
   $G=(1-c)/(1-2c)$ equals $\Phi_{T,N}$ with
   $$T=\frac{1-\gamma}{1-2\gamma p},\qquad N=\frac{p}{1-2p},$$
   and $\gamma=1/2$ maps exactly to $T=\eta_{AD}(N)=(N+\tfrac12)/(N+1)$. *(Lean:
   `gadc_decomposition`, `loss_gain_composition`, `transm_half_eq_etaAD`.)*
2. **[sketch]** (LAN transfer, non-unital extension.) Fix $p\in(0,1/2)$ and $\gamma\in(0,1)$.
   Embed Fock levels $0,\dots,K$ into $\operatorname{Sym}^n(\mathbb C^2)$ by Dicke states
   around the ground state $|0\rangle$. For every density operator $\rho$ on these levels,
   $\liminf_n I_c(\rho,\mathcal A_{\gamma,p}^{\otimes n})\ge I_c(\rho,\mathcal D_L\circ
   \Phi_{T,N})$ for every Fock truncation-and-flag decoder $\mathcal D_L$. The same holds for
   $m$ modes and $\Phi_{T,N}^{\otimes m}$. Consequently, $Q(\Phi_{T,N})>0$ implies
   $Q(\mathcal A_{\gamma,p})>0$.
3. **[sketch]** (Main bound, conditional.) Assume Claim 2 and Theorem 2 of
   Mele–Catalano–Fanizza–Giovannetti–Lami, arXiv:2607.27449v2 (unrefereed). That theorem says
   $Q(\Phi_{T,N})>0$ for $T>\eta^*(N)=(8N^2+9N+2)/(4(2N+1)(N+1))$, together with the
   Holevo–Werner Gaussian bound above $\eta_G(N)$. Then for $0<p<1/2$,
   $$Q(\mathcal A_{\gamma,p})>0\quad\text{whenever}\quad 0<\gamma<\frac{2-p}{2(2-p^2)},$$
   hence $\gamma^*(p)\ge (2-p)/(2(2-p^2))$. The algebraic equivalence
   $\eta^*(N)<T\iff\gamma<(2-p)/(2(2-p^2))$ and the gap formula $1/2-\gamma_M=p(1-p)/(2(2-p^2))$
   are fully proved and formalized in Lean (`etaStar_lt_transm_iff`, `half_sub_gammaBound`); only the two cited inputs make the claim a sketch.
4. **[sketch]** (Gaussian-only version, depending on Claim 2 alone and the classical Holevo–Werner
   formula.) $\gamma^*(p)\ge\gamma_G(p)=\bigl(1+\exp\frac{(1-p)\ln(1-p)-p\ln p}{1-2p}\bigr)^{-1}$,
   with $\gamma_G\to2/(2+e)$ as $p\to1/2$.
5. **[heuristic]** (Reported certified point.) MCFGL report a computer-certified $Q>0$ at
   $(\eta,\nu)=(0.7841,1)$. I read this in the abstract-level summary only; SM Sec. III.4 was not
   checked. Under Claim 2 it pulls back to $p=1/3$, giving $\gamma^*(1/3)\ge0.45236$.
6. **[heuristic]** On a 5000-point grid of $p\in[10^{-4},0.4999]$,
   $\gamma_M(p)>\gamma_{\rm rep}(p)$ and $\gamma_M(p)>\gamma_G(p)$. Here $\gamma_{\rm rep}$ is
   the root of Claim 1 of `2026-12-12-codex-new-r1-h.md`. Asymptotically
   $\gamma_M=1/2-p/4+O(p^2)$, against $1/2-p/2+O(p^2)$ there and the single-use
   $1/2-(p/4)(\ln(1/p)+\dots)$. *(The grid statement is a floating-point computation, not an
   interval certificate; the asymptotic comparison is exact.)*
7. **[proved]** (Dead end, upper side.) The convex hull of antidegradable channels cannot push
   $\gamma^*(p)$ below $1/2$ by itself, because the set of antidegradable channels is already
   convex. Data processing through the decomposition of Claim 1 gives $Q=0$ only for
   $\gamma\ge1/(2-p)\ge1/2$.

## Details

**Claim 1.** The GADC acts on Bloch vectors as $(x,y,z)\mapsto(\sqrt\eta x,\sqrt\eta y,\eta
z+\gamma(1-2p))$. Downward damping $\mathcal A_{t,0}$ gives $(\sqrt{1-t}\,x,\sqrt{1-t}\,y,(1-t)z+t)$.
Upward damping $\mathcal X_c$ gives $(\sqrt{1-c}\,x,\sqrt{1-c}\,y,(1-c)z-c)$. The composite has
contraction $(1-t)(1-c)=\eta$ and translation $(1-c)(1+t)-1=\gamma(1-2p)$ for the stated $t$.
Both channels are phase covariant, and a qubit channel is determined by its affine Bloch map, so
the two channels are equal. Numerically the maximum Kraus-level discrepancy on random inputs is
$3\times10^{-16}$ (`code/thresholds.py`).

For the bosonic part, covariances in vacuum units transform as $V\mapsto\tau V+(1-\tau)$ under
loss and $V\mapsto GV+(G-1)$ under amplification. The composite is phase-insensitive with
$T=\tau G=\eta/(1-2c)$ and added noise $y=G(2-\tau)-1=\gamma/(1-2c)$. Moreover
$y=(1-T)(2N+1)$ with $2N+1=1/(1-2p)$. A phase-insensitive Gaussian channel is determined by
$(T,y)$, and the canonical form with $T<1$ is $\Phi_{T,N}$.

The antidegradability value $\eta_{AD}(N)=(N+1/2)/(N+1)$ is stated in arXiv:2607.27449. I
rederived it from the minimal-noise symmetric Gaussian broadcast: the noise operators need
$[n,n^\dagger]=1-T$ and $[n,n'^\dagger]=-T$, forcing added noise at least $T$ in vacuum units
when $T\ge1/2$. At $\gamma=1/2$, $T=1/(2(1-p))=(N+\tfrac12)/(N+1)$.

**Claim 2 (what changes from the unital proof).** I follow §1 of
`attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, which
`2026-12-02-claude-audit.md` there re-checked. The channel enters only through the one-qubit
output $\omega_n$ of $|\varphi_n\rangle\propto|0\rangle+\alpha|1\rangle/\sqrt n$. For the GADC,
$\omega_n$ has transverse Bloch components $\sqrt\eta\cdot2\alpha/\sqrt n$. Its polar component is
$\eta(1-2|\alpha|^2/n)/(1+|\alpha|^2/n)+\gamma(1-2p)=b+O(1/n)$ with $b=1-2\gamma p\in(0,1)$.
This is the same form as their $\mathcal M_{a,b}$ output with $a=\sqrt\eta$. Their steps then go
through verbatim:

- the length replacement costs $O(n^{-2})$ relative entropy per qubit;
- Guță–Kahn LAN applies, with the limiting displaced thermal state of amplitude $a\alpha/\sqrt b$
  and mean photon number $(1-b)/(2b)=c/(1-2c)$;
- the coherent-state density and Winter-continuity steps do not involve the channel.

The limit $\operatorname{Amp}_{(1+b)/(2b)}\circ\operatorname{Loss}_{2a^2/(1+b)}$ is
$\operatorname{Amp}_{(1-c)/(1-2c)}\circ\operatorname{Loss}_{\eta/(1-c)}$, the channel of Claim 1.
Their bound $2a\le1+b$, which ensured $\tau\le1$, is replaced by the direct fact
$\tau=\eta/(1-c)\le1$.

Only the qubit-to-oscillator map $T_n$ is needed, via data processing:
$I_c(\rho,\mathcal B_n)\ge I_c(\rho,T_n\mathcal B_n)\to I_c(\rho,\mathcal D_L\Phi)$. For $m$
modes use $nm$ qubits and $T_n^{\otimes m}$; convergence of tensor products of trace-norm
convergent channel sequences on finite-rank inputs is routine. This step is a sketch because the
underlying LAN transfer is itself an unrefereed repository proof, and I did not re-derive
Guță–Kahn.

*Numerical check of the parameter identification* (`code/dicke_transfer_check.py`). I used a
$\{|D_0\rangle,|D_1\rangle\}$ input with purification weight $w$ and computed the exact qubit
coherent information for $n\le11$ against the bosonic value (Fock cutoff 60):

| $(\gamma,p,w)$ | $n=5$ | $n=8$ | $n=11$ | $\Phi_{T,N}$ (this map) | naive $T=1-\gamma$ |
|---|---|---|---|---|---|
| $(0.30,0.20,0.5)$ | 0.227456 | 0.228769 | 0.229315 | 0.230639 | 0.005978 |
| $(0.15,0.30,0.4)$ | 0.525516 | 0.526530 | 0.526950 | 0.527971 | 0.190052 |

The qubit values increase monotonically, with $O(1/n)$ gaps, toward the predicted bosonic value.
They rule out the naive identification of the GADC with the thermal attenuator of transmissivity
$1-\gamma$.

**Claim 3.** By Claim 1, $\eta^*(N)$ in terms of $p$ is $(2+p-2p^2)/(4(1-p))$, and
$$T-\eta^*(N)=\frac{(1-2p)\bigl[(2-p)-\gamma(4-2p^2)\bigr]}{4(1-p)(1-2\gamma p)},$$
which is positive iff $\gamma<(2-p)/(2(2-p^2))$. This is formalized in Lean. MCFGL Theorem 2
covers $\eta^*(\nu)<\eta\le\eta_G(\nu)$. For $\eta>\eta_G(\nu)$ the Gaussian thermal input
already has positive coherent information at finite energy, since the Gaussian value increases
to its positive infinite-energy limit. MCFGL's input for Theorem 2 is a finite-energy
equal mixture of two displaced squeezed states on a single mode. Truncating it to finitely many
Fock levels and flag-truncating the output preserves positivity, by energy-constrained continuity
(Winter 2016), as in the two-Pauli transfer. Then Claim 2 gives $Q(\mathcal A_{\gamma,p})>0$.
Monotonicity in $\gamma$ holds because GADCs with the same $p$ compose by multiplying $\eta$.
The capacity is only shown positive: the rate per qubit of this construction tends to zero with
$n$.

**Claim 4.** The Gaussian coherent information of $\Phi_{T,N}$ is
$\log\frac{T}{1-T}-g(N)$. Substituting $T/(1-T)=(1-\gamma)/(\gamma(1-2p))$ and
$(1-2p)e^{g(N)}=\exp\frac{(1-p)\ln(1-p)-p\ln p}{1-2p}$ (natural units) gives $\gamma_G$. The
$p\to1/2$ limit of the exponent is $1-\ln2$, so $\gamma_G(1/2^-)=2/(2+e)\approx0.42388$. This
matches the additive-noise Gaussian threshold $v=1/e$ under
$v=(1-\eta)/(2\eta)$.

**Comparison table** (`python3 code/thresholds.py`). $\gamma_1$ is the single-letter threshold
with diagonal inputs; $\gamma_{\rm rep}$ is from `2026-12-12-codex-new-r1-h.md`, Claim 1.

| $p$ | $\gamma_1$ | $\gamma_{\rm rep}$ | $\gamma_G$ | $\gamma_M=\frac{2-p}{2(2-p^2)}$ |
|---|---|---|---|---|
| 0.01 | 0.48714 | 0.49514 | 0.49079 | 0.49752 |
| 0.05 | 0.45956 | 0.47819 | 0.47196 | 0.48811 |
| 0.10 | 0.43897 | 0.46116 | 0.45778 | 0.47739 |
| 0.20 | 0.41455 | 0.43614 | 0.44054 | 0.45918 |
| 0.30 | 0.40102 | 0.41902 | 0.43075 | 0.44503 |
| 1/3 | 0.39805 | 0.41459 | 0.42857 | 0.44118 |
| 0.40 | 0.39392 | 0.40733 | 0.42553 | 0.43478 |
| 0.49 | 0.39171 | 0.40055 | 0.42390 | 0.42900 |

At $p=0.1$, Bhalerao–Leditzky's best reported numerical code point is $\gamma=0.44035$.

At $p=1/2$ the map degenerates ($N=\infty$, $T=1$) to the additive-noise channel. There the unital
transfer of the two-Pauli attempt applies directly, since $\mathcal A_{\gamma,1/2}$ has Bloch
multipliers $(\sqrt\eta,\sqrt\eta,\eta)$. Lin's certificate at $v=159/400$
(arXiv:2612.04887) then gives $\gamma^*(1/2)>159/359\approx0.44290$. This agrees with
`attempts/bb84-channel-quantum-capacity/2026-12-12-codex-new-r1-c.md` after translating
$q=(1-\sqrt\eta)/2$, and it improves the $2/5$ of `2026-12-12-codex-new-r1-h.md`.

**Claim 7.** A channel $\mathcal N$ is antidegradable iff its Choi state is $2$-extendible on
the output. Indeed, from a symmetric broadcast $A\to BB'$ with both marginals $\mathcal N$, the
complementary channel to $B$ has $B'$ as part of its environment. The $2$-extendible states with
a fixed input marginal form a convex set, so a convex combination of antidegradable channels is
antidegradable. In particular the flagged-mixture trick gives nothing beyond antidegradability.
For data processing, $Q(\mathcal X_c\circ\mathcal A_{t,0})\le Q(\mathcal A_{t,0})$, which
vanishes iff $t\ge1/2$, i.e. $\gamma\ge1/(2-p)$. The bound $\le Q(\mathcal X_c)$ needs
$c\ge1/2$, which is impossible for $\gamma<1$ and $p\le1/2$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/GadcThermalAttenuatorMap.lean` formalizes the algebra of
  Claims 1 and 3: the Bloch-level decomposition, the loss/gain composition with $(T,y)$, the
  antidegradability-point identity, the formula for $\eta^*$, the exact difference formula, the
  equivalence $\eta^*<T\iff\gamma<\gamma_M$, the gap formula, and $\eta_{AD}<\eta^*$. The file
  ends with a `run_cmd` guard for standard axioms. `lake build
  InfoTheory.PaperProofs.GadcThermalAttenuatorMap` succeeded, and `lake env leanchecker
  InfoTheory.PaperProofs.GadcThermalAttenuatorMap` exited 0. The analytic transfer (Claim 2) and
  the bosonic theorem are **not** formalized.
- **Numerics.** Both scripts are in `code/` and use exact parameters in their `__main__`
  blocks. `thresholds.py` produces the threshold table and the decomposition check, and
  `dicke_transfer_check.py` the convergence table. The small-$n$ convergence supports the
  parameter identification but does not prove it.
- **No frozen statement.** The problem has `lean_status: pending`, so there is no frozen
  statement, and this is not a formal resolution.
- **Conditional dependencies.** (i) The repository's LAN transfer, unrefereed, re-audited
  in-repo. (ii) MCFGL Theorem 2 (arXiv:2607.27449v2, unrefereed). I read only the main-text
  statements through the HTML version, not the full SM proof. Note that MCFGL write $\eta$ for
  transmissivity and $\nu$ for photon number.

## Dead ends

- **Convex hull of antidegradable channels** (Claim 7): this is convex already, so it gives
  nothing. I first tested whether the Bell-diagonal antidegradable region is non-convex near the
  BB84 point, using an LP over 20000 sampled boundary points (`code/pauli_hull.py`). Then I
  noticed the 2-extendibility argument, which settles the question.
- **Data processing through the decomposition $\mathcal X_c\circ\mathcal A_{t,0}$**: zero only
  for $\gamma\ge1/(2-p)$.
- **Bosonic converse**: the LAN map runs only from qubit codes to oscillators. A zero-capacity
  statement for the thermal attenuator gives no upper bound on $Q(\mathcal A_{\gamma,p})$. Any
  improvement of $\gamma^*(p)\le1/2$ needs a zero-capacity mechanism for qubit channels beyond
  antidegradability; none is known.
- **Rates**: the transfer proves positivity only, with rate per qubit tending to zero. It cannot
  give the exact value of $Q$ asked for in the problem.

## References

- Prior attempts:
  - `attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-codex-new-r1-h.md`
    (Claim 1 is improved here; Claim 2 is untouched).
  - `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md` (LAN transfer,
    Claim 1) and `attempts/quantum-capacity-two-pauli/2026-12-02-claude-audit.md`.
  - `attempts/bb84-channel-quantum-capacity/2026-12-12-codex-new-r1-c.md` (the $p=1/2$ analogue).
- F. A. Mele, G. Catalano, M. Fanizza, V. Giovannetti, L. Lami, "Bosonic quantum communication
  beyond the thermal threshold," arXiv:2607.27449v2 (Nov. 2026), Theorems 1–4 and $\eta_{AD}$,
  $\eta_G$, $\eta^*$.
- R. G. Ahmed et al., "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747v3: a
  depolarizing-to-thermal-attenuator limit. It does not mention the GADC.
- M. Lin, "Tighter bounds on the quantum capacity of the additive Gaussian noise channel,"
  arXiv:2612.04887v1.
- M. Guță and J. Kahn, "Local asymptotic normality for qubit states," PRA 73, 052108 (2006),
  Thm. 1.1. A. S. Holevo and R. F. Werner, PRA 63, 032312 (2001) (Gaussian coherent information).
  A. Winter, arXiv:1507.07775 (energy-constrained continuity).
- S. Khatri, K. Sharma, M. M. Wilde, Phys. Rev. A (2020), arXiv:1903.07747 (antidegradability at
  $\gamma\ge1/2$). S. Bhalerao and F. Leditzky, arXiv:2508.09978 (GADC code numerics).
  M. Rosati, A. Mari, V. Giovannetti, Nat. Commun. 9, 4339 (2018), which calls the GADC the
  "qubit thermal attenuator". In their naming the qubit and bosonic transmissivities are both
  $1-\gamma$, which Claim 2 shows is **not** the asymptotic correspondence.
- **Novelty check.** Web searches for "generalized amplitude damping" with "thermal
  attenuator", "symmetric subspace", "bosonic limit", "Dicke", "local asymptotic normality" and
  "Holstein–Primakoff" found no GADC-to-thermal-attenuator capacity transfer. I also checked
  Ahmed et al. v3 (depolarizing only) and MCFGL v2 (no qubit or GADC mention in the parts read).
  I make no priority claim beyond these searches.
