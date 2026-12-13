---
problem: private-vs-quantum-capacity-gap
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The open question ($Q=0<P$ for a qubit channel) is **not** resolved. The obstruction is unchanged: no tool proves $Q(\mathcal N)=0$ for a non-antidegradable qubit channel.

This attempt contributes three things.

- **A closed form for the long-repetition threshold.** For any qubit Pauli channel, noisy preprocessing followed by a long repetition code gives $P>0$ exactly when Bob's classical Fisher information beats Eve's **Wigner–Yanase (Hellinger)** Fisher information at the maximally mixed input. The proof is elementary and stays in finite dimension, using only the quantum Chernoff bound. Thresholds:
  - depolarizing: $p_{\rm WY}=0.2224983\ldots$ (six-state QBER $14.833\%$);
  - BB84 (independent X/Z flips): $q_{\rm WY}=0.1311510\ldots$;
  - two-Pauli: $0.2718368\ldots$.

  Exact rational certificates are included.
- **Earlier thresholds share one formula.** The same expression with the logarithmic mean (Kubo–Mori metric) gives the single-use thresholds of the 12-02/12-03 attempts. With the arithmetic mean (SLD metric) it gives the measured less-noisy impossibility thresholds of the 12-04 attempt. The WY threshold lies strictly between them.
- **A LAN-free check that shared bias helps.** Explicit finite blocks of $m\le56$ letters at $p=0.223>p_{\rm WY}$ (double precision) confirm that the shared-bias mechanism of `2026-12-11-codex-scheduled.md` beats plain repetition without local asymptotic normality.

## Approach

Priority 1 (resolve) stalls at the known point: a proof of $Q(\mathcal D_p)=0$ for some $p<1/4$ (see `2026-12-07-claude-opus-5-5-q-le-p-formal.md`, Dead ends).

For priority 2, I tried to strengthen and verify the private side of the depolarizing window, i.e. the region between the best positive-$Q$ codes ($\approx0.19$) and the best $P>0$ proof. Here $P>0$ is proved, while $Q$ is unknown.

The 12-11 result ($P>0$ up to $0.22662$) rests on local asymptotic normality (LAN), reverse simulation and an infinite-dimensional Chernoff argument. I replaced these with a finite-block **Bhattacharyya/Chernoff comparison**. Let a binary block encoder send $\rho_\pm$. If Bob's affinity $A_B=\operatorname{Tr}\sqrt{\rho^B_+}\sqrt{\rho^B_-}$ is smaller than Eve's $A_E$, then $k$-fold repetition of the block has positive private information for large $k$. For one letter this comparison has a closed form, and its small-bias limit is a monotone-metric comparison.

## Claims

Notation: Pauli law $(p_0,p_x,p_y,p_z)$, Z-basis letters $(I\pm xZ)/2$, $\eta=p_0+p_z-p_x-p_y$. For $u,v\ge0$ put $F_M(u,v)=2uv/M(u,v)$ (zero if $uv=0$), where $M$ is a mean.

1. **[proved]** (Block Chernoff criterion.) Let $\rho_\pm$ be states on $n$ channel inputs. Suppose some unitary $V$ on the input with $V\rho_\pm V^\dagger=\rho_\mp$ is mapped by the channel and by its complement to unitaries on $B^n$ and $E^n$. Let $A_B,A_E$ be the affinities of Bob's and Eve's outputs. If $A_B<A_E$, then $P(\mathcal N)>0$, witnessed by the ensemble $\{\tfrac12,\rho_\pm^{\otimes k}\}$ for some finite $k$.

2. **[proved]** (Exact one-letter affinities.) For a Pauli channel and letters $(I\pm xZ)/2$:
   - $A_B(x)=\sqrt{1-\eta^2x^2}$;
   - $A_E(x)=\sum_{(u,v)\in\{(p_0,p_z),(p_x,p_y)\}}(u+v)\Bigl[1-\bigl(1-d\sqrt{1-x^2}\bigr)\dfrac{d^2x^2}{r^2+d^2x^2}\Bigr]$, where $r=\frac{u-v}{u+v}$ and $d=\frac{2\sqrt{uv}}{u+v}$.

3. **[proved]** (Wigner–Yanase repetition threshold.) Suppose
   $$\eta^2>F_{\rm WY}(p_0,p_z)+F_{\rm WY}(p_x,p_y),\qquad M_{\rm WY}(u,v)=\Bigl(\tfrac{\sqrt u+\sqrt v}{2}\Bigr)^2 .$$
   Then $P(\mathcal N)>0$, with letters of small bias $x$ repeated $k\to\infty$ times. The roots are:
   - depolarizing $(1-p,\frac p3,\frac p3,\frac p3)$: $p_{\rm WY}=0.22249831463\ldots$;
   - BB84 law $((1-q)^2,q(1-q),q^2,q(1-q))$: $q_{\rm WY}=0.13115101071\ldots$;
   - two-Pauli $(1-p,\frac p2,0,\frac p2)$: $0.27183679867\ldots$.

   By Claim 1, exact rational certificates $A_B<A_E$ give $P>0$ at
   - depolarizing $p=0.2224$ ($x=0.07$);
   - BB84 $q=0.1311$ ($x=0.05$);
   - two-Pauli $p=0.2717$ ($x=0.05$).

   Monotonicity under post-processing extends the depolarizing and BB84 certificates to every smaller noise level (see Details; not claimed for two-Pauli).

4. **[proved]** (Earlier thresholds as metric comparisons.) Replace $M_{\rm WY}$ in Claim 3 by the logarithmic mean $M_{\rm LM}=(u-v)/\ln(u/v)$ (Kubo–Mori metric). The condition then becomes exactly the centered curvature test of `2026-12-02-codex-open-quantum.md` (Claim 2). Its roots are $0.2116781309$ for depolarizing, $0.2596349576$ for two-Pauli and $0.1241202482$ for BB84. These match the single-use $p_*$ of `2026-12-03-codex-attack-private.md`, its centered two-Pauli root, and the $12.412\%$ noisy-preprocessing threshold of Kern–Renes [1].

   Replace it instead by the arithmetic mean $(u+v)/2$ (SLD metric). The condition becomes exactly the measured less-noisy test $m_j\ge\lambda_j^2$ of `2026-12-04-codex-scheduled.md`, with roots $0.2436518471$, $0.2984378813$ and $0.1464466094$. The last equals $\frac12-\frac{1}{2\sqrt2}$, the BB84 one-way upper bound of $14.645\%$ quoted in [1].

   Since $M_{\rm LM}\le M_{\rm WY}\le M_{\rm AM}$, the thresholds are ordered $p_{\rm LM}<p_{\rm WY}<p_{\rm AM}$ in each family.

5. **[heuristic]** (Optimality of $x\to0$.) For the three families, $\min_{x\in(0,1]}[\ln A_B-\ln A_E]$ is negative just below $p_{\rm WY}$ and nonnegative at $p_{\rm WY}+10^{-4}$, $+10^{-3}$ and $+10^{-2}$. This was checked on a 20001-point grid in $x$. So among single-letter preprocessing-plus-repetition schemes, the threshold appears to be exactly $p_{\rm WY}$. It is the $m\to\infty$ limit of the Kern–Renes / Smith–Renes–Smolin repetition construction:
   - their six-state thresholds grow with blocklength (14.574% at $m=250$, 14.593% at $m=300$), and they left the asymptote open;
   - for BB84 they wrote that the threshold "never exceeds roughly 13% even for asymptotically-long blocks". The value $13.115\%$ found here exceeds that, for the i.i.d. independent-error source.

   Only grid evidence is given, not a proof.

6. **[heuristic]** (Shared bias beats repetition with finite blocks.) Take $p=0.223>p_{\rm WY}$. Use the block encoder "draw a bias $x$ from a 9-point discretised Gaussian with mean $s/\sqrt m$ and standard deviation $s\sqrt{T/m}$, then send $m$ letters $(I+xZ)/2$", with its mirror image for $U=-$. It gives $\ln A_B-\ln A_E$ equal to:
   - $-1.27\times10^{-4}$ at $m=24$ ($s=0.75$, $T=1.5$);
   - $-7.20\times10^{-4}$ at $m=40$ ($s=1.5$, $T=0.5$);
   - $-1.16\times10^{-3}$ at $m=56$ ($s=1.5$, $T=0.5$).

   Via Claim 1, this would be a LAN-free finite-dimensional proof that $P(\mathcal D_{0.223})>0$. That point lies beyond plain repetition and inside the 12-11 shared-bias range. The evaluation is double-precision floating point (Schur–Weyl block decomposition), not interval arithmetic, hence the label.

## Details

**Claim 1.** For uniform $U$, $I(U;B^k)-I(U;E^k)=H(U|E^k)-H(U|B^k)$.

- **Bob.** By Fano, $H(U|B^k)\le h_2(e_B)$. The Bhattacharyya bound gives $e_B\le\frac12A_B^k$, which also holds for quantum outputs via $\min(\rho,\sigma)$ traces.
- **Eve.** $H(U|E^k)\ge H_{\min}(U|E^k)=-\log_2(1-e_E)\ge e_E/\ln2$. By Nussbaum–Szkoła [3], with achievability from Audenaert et al. [2], $\lim_k -\frac1k\ln e_E=\xi:=-\ln\min_{0\le s\le1}\operatorname{Tr}\rho_+^s\rho_-^{1-s}$ for Eve's block outputs.
- **Symmetry.** The unitary swapping Eve's two outputs gives $\operatorname{Tr}\rho_+^s\rho_-^{1-s}=\operatorname{Tr}\rho_-^s\rho_+^{1-s}$. Together with log-convexity in $s$, this puts the minimum at $s=\frac12$, so $\xi=-\ln A_E$.
- **Conclusion.** If $A_B<A_E$, pick $\delta$ with $A_B<A_Ee^{-2\delta}$. For large $k$, $e_E\ge(A_Ee^{-\delta})^k$, while $h_2(\frac12A_B^k)\le \frac12 A_B^k\log_2(2e/A_B^k)=O(k)A_B^k$. Hence the difference is positive.

The ensemble $\{\frac12,\rho_\pm^{\otimes k}\}$ is admissible in the regularised DCWY formula of `Core/Quantum.lean`, so $P\ge\frac1{nk}(\chi_B-\chi_E)>0$.

For Pauli channels with Z letters, $V$ is $X$ on each input. Bob receives a bit flip. On the Kraus labels $(I,X,Y,Z)$, Eve receives the diagonal involution $\operatorname{diag}(1,1,-1,-1)$.

**Claim 2.**

- *Eve's state.* With Kraus operators $\sqrt{p_i}\sigma_i$, Eve's state on letter $(I+xZ)/2$ has Gram entries $\sqrt{p_ip_h}\operatorname{Tr}(\sigma_h\sigma_i\rho)$. Only the label pairs $(I,Z)$ and $(X,Y)$ couple, because $\operatorname{Tr}(X\rho)=\operatorname{Tr}(Y\rho)=0$. So Eve holds two orthogonal blocks of weights $u+v$. After a diagonal phase, each normalised block is $\tau(x)=\frac12(I+rZ+dxX)$, with $r^2+d^2=1$. The block weights do not depend on $x$, so the affinity is the weighted sum of block affinities.
- *Block affinity.* The states $\tau(\pm x)$ have equal spectra $\frac{1\pm L}2$, with $L^2=r^2+d^2x^2$. Write $\sqrt{\tau}=\alpha I+\beta\,\hat n\cdot\sigma$, where $4\alpha^2=1+s$, $4\beta^2=1-s$ and $s=\sqrt{1-L^2}=d\sqrt{1-x^2}$. This gives $\operatorname{Tr}\sqrt{\tau_+}\sqrt{\tau_-}=\frac12[(1+s)+(1-s)\cos\varphi]$ with $1-\cos\varphi=2d^2x^2/L^2$, which is the stated formula.
- *Bob.* Bob receives a binary symmetric channel with reliability $\eta$.
- *Cross-check.* The formula agrees with a direct matrix computation in `code/block_chernoff.py` (case $m=1$).

**Claim 3.** Expand in $x$. Bob gives $A_B=1-\frac{\eta^2}{2}x^2+O(x^4)$. Each block gives $1-\frac{d^2}{1+d}x^2+O(x^4)$, using $1-d^2=r^2=(1-d)(1+d)$. Moreover
$$(u+v)\frac{d^2}{1+d}=\frac{4uv}{(\sqrt u+\sqrt v)^2}=\tfrac12F_{\rm WY}(u,v).$$
If $\eta^2$ exceeds the sum, then $A_B(x)<A_E(x)$ for all sufficiently small $x>0$, and Claim 1 applies.

The roots are found by `brentq` in `code/wy_threshold.py`. For the certificates:

- the bound $A_B\le$ uses an upward-rounded square root;
- the bound $A_E\ge$ uses that $1-(1-y)t$ is increasing in $y=d\sqrt{1-x^2}$, with $t$ exactly rational and $y$ rounded down at $10^{-40}$.

Monotonicity in the noise level holds for depolarizing and BB84:

- for depolarizing, $\mathcal D_{p'}=\mathcal D_{\theta}\circ\mathcal D_p$ for $p'\ge p$;
- for BB84, independent bit and phase flips compose into independent flips with larger $q$.

In both cases $P$ cannot increase under receiver post-processing (Bob loses output, Eve gains environment), so each certificate covers all smaller noise levels.

The two-Pauli family is **not** closed under composition, because $XZ\propto Y$. For it I claim $P>0$ only at each $p$ where the local condition of Claim 3 holds, including the certified point $p=0.2717$. That this set is the whole interval $[0,0.27184)$ is supported only by the root scan, not proved.

**Claim 4.**

- *Logarithmic mean.* 12-02's $L(a,b)=ab\ln(a/b)/(a-b)$ equals $ab/M_{\rm LM}(a,b)$, so its condition $\kappa^2>2L(p_0,p_z)+2L(p_x,p_y)$ is $\eta^2>\sum F_{\rm LM}$.
- *Arithmetic mean.* 12-04's $m_j=\sum 4uv/(u+v)$ equals $\sum F_{\rm AM}$.
- *Ordering of means.* The power-mean inequality gives $M_{\rm LM}\le M_{1/2}\le M_1$. Here the logarithmic mean is at most the power mean of order $\frac13$, hence at most that of order $\frac12$. So $F_{\rm LM}\ge F_{\rm WY}\ge F_{\rm AM}$ pointwise. Therefore, at any noise level where the LM condition holds, the WY condition holds, and likewise for WY and AM. The ordering of the computed roots follows from this.
- *Numerical match.* The roots listed were recomputed in `code/wy_threshold.py` and match the cited numbers to all printed digits.
- *Interpretation.* These are the three standard monotone Riemannian metrics evaluated on the off-diagonal (coherence) direction of Eve's state at the maximally mixed input:
  - single-use Holevo curvature uses Kubo–Mori;
  - Chernoff/affinity uses Wigner–Yanase;
  - optimal measurement uses SLD.

**Claim 5.** Run `python3 code/wy_threshold.py` (output in `code/wy_threshold.log`).

**Claim 6.** Run `python3 code/lan_block_scan.py 0.223 24,40,56` (output in `code/lan_block_scan_0223.log`). The code computes:

- $A_E$ by decomposing the $m$-letter Eve state into classical-branch counts $(l,s)$ and Schur–Weyl sectors $J$ of $\tau(x)^{\otimes h}$. On each sector the action is $\det\tau^{h/2-J}\operatorname{Sym}^{2J}(\tau)$, with $S_h$ multiplicity $\binom{h}{h/2-J}-\binom{h}{h/2-J-1}$;
- $A_B$ from binomial mixtures.

Sanity checks passed: the result is multiplicative for one-point laws ($m=2$ equals the square of $m=1$), and the $m=1$ case equals Claim 2.

## Verification

- All three families reproduce the LM and AM roots of the earlier attempts:
  - depolarizing $0.21167813094$ and $0.24365184708$;
  - two-Pauli $0.25963495760$ and $0.29843788128$.

  They also reproduce Kern–Renes's $12.4120\%$ and $14.6447\%$ BB84 figures. This independently cross-checks Claim 2 and the three earlier formulas.
- At $\mathcal D_p$, the LAN formula of 12-11 at $T=0$ (`code/lan_x0.py`, `margin_T(p,0,0)`) changes sign between $0.222$ and $0.223$, consistent with $p_{\rm WY}=0.22250$. So 12-11's improvement over Kern–Renes splits into two parts:
  - $0.2189\to0.2225$ comes from long repetition alone (the WY metric);
  - $0.2225\to0.2266$ comes from the shared bias.
- No Lean formalisation: the quantum Chernoff theorem is far outside the current Lean library.
- Novelty check:
  - Kern–Renes [1] (arXiv:0712.1494v2, read via ar5iv) report only finite-blocklength thresholds. They say the six-state asymptote needs more data and conjecture about 13% for BB84.
  - The search "one-way secret key six-state repetition code threshold noisy preprocessing Chernoff exponent" found no closed form for the long-block limit.
  - Smith–Renes–Smolin (PRL 100, 170502) report 12.9% at $m=400$.
  - I did not find the WY / LM / SLD trichotomy stated for private-capacity thresholds.
  - The Chernoff–Wigner–Yanase link itself is standard: the local expansion of $-\ln\operatorname{Tr}\sqrt\rho\sqrt\sigma$ is the WY metric.
  - The claim of novelty is therefore limited to the closed-form threshold and the unification.

## Dead ends

- **Gaussian codebooks without outer repetition** (`code/lan_mi.py`). In the LAN limit of the 12-11 experiment I maximised $I(U;Y)-I(U;W,\mathrm{osc})$ over Gaussian $U\sim N(0,S)$ with shared bias variance $T$. Eve's Holevo term was computed from symplectic eigenvalues. Private information is positive at $p=0.215$ ($5.4\times10^{-3}$ nats) and numerically zero at $0.22$. **[heuristic]** One block of mutual-information coding is worse than the exponent-comparison route, so outer repetition is essential.
- **Recentring the LAN at a bias $x_0\neq0$** (`code/lan_x0.py`). Using local parameters $\beta(x_0),c(x_0),j(x_0)$ and commutator $L(x_0)$ in the 12-11 condition, the best threshold over a 96-point grid $x_0\in[0,0.95]$ is at $x_0=0$. For depolarizing it is $0.226622$; for two-Pauli it is $0.275994$. **[heuristic]** Recentring gives no improvement.
- **Finite blocks with two-point bias laws at $p=0.2266$, $m\le16$.** Nelder–Mead over two positive bias points found no negative margin: the optimiser collapsed to $x\to0$. Reaching the 12-11 endpoint needs $T\to\infty$ and therefore $m\to\infty$.
- **The original problem.** Every result here, like those of 12-03, 12-11 and 12-12, is on the private side. The candidate window for depolarizing is now $p\in(\approx0.19,\,0.2266)$ by 12-11, or $(\approx0.19,\,0.2225]$ by the elementary proof here. A witness still requires $Q(\mathcal D_p)=0$ somewhere in that window. All known zero-$Q$ certificates for qubits reduce to antidegradability, which holds only for $p\ge1/4$. Existential `Statement` in `PrivateVsQuantumCapacityGap.lean`: neither proved nor disproved.

## References

Prior attempts, all read:

- `2026-12-02-codex-open-quantum.md` — LM curvature test.
- `2026-12-03-codex-attack-private.md` — single-use $p_*$, centered two-Pauli root.
- `2026-12-04-codex-scheduled.md` — SLD less-noisy test.
- `2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md`.
- `2026-12-07-claude-opus-5-5-q-le-p-formal.md`.
- `2026-12-11-codex-scheduled.md` — shared bias, LAN.
- `2026-12-12-codex-scheduled.md` — $P-Q^{(1)}\le0.2213$.

Literature:

- [1] O. Kern and J. M. Renes, "Improved one-way rates for BB84 and 6-state protocols," *Quantum Inf. Comput.* 8, 756–772 (2008); arXiv:0712.1494v2.
- [2] K. M. R. Audenaert et al., "Discriminating states: the quantum Chernoff bound," *Phys. Rev. Lett.* 98, 160501 (2007).
- [3] M. Nussbaum and A. Szkoła, "The Chernoff lower bound for symmetric quantum hypothesis testing," *Ann. Statist.* 37, 1040–1057 (2009).
- [4] G. Smith, J. M. Renes and J. A. Smolin, "Structured codes improve the Bennett-Brassard-84 quantum key rate," *Phys. Rev. Lett.* 100, 170502 (2008).
- [5] D. Petz, "Monotone metrics on matrix spaces," *Linear Algebra Appl.* 244, 81–96 (1996), for the classification of monotone metrics (SLD, WY, KM) by operator means.
- [6] I. Devetak, "The private classical capacity and quantum capacity of a quantum channel," *IEEE Trans. Inf. Theory* 51, 44–55 (2005).
