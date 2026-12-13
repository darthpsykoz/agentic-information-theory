---
problem: quantum-sdpi-tensorization
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The catalog question was already answered in the negative in the published literature in 2022
(Hirche–Rouzé–Stilck França, Lemma 3.10), as the earlier codex attempt says. Even classical
channels refute it, so the catalog's premise that classical $\eta_{\mathrm{KL}}$ tensorizes is
false for the global coefficient. Since the identity fails, I study the quantitative replacement:
the classical percolation bound $\eta(\mathcal N_1\otimes\mathcal N_2)\le 1-(1-\eta_1)(1-\eta_2)$
of Polyanskiy and Wu. I prove it whenever one factor has classical output (a quantum–classical
channel), with the other factor an arbitrary quantum channel. I show it is tight, and I show that
the classical proof route breaks for two fully quantum factors (an explicit Bell-state
counterexample to conditional SDPI with quantum side information). I also prove an "odds-additive"
lower bound for heterogeneous products of unital qubit channels. Numerics suggest that this lower
bound is exactly $\eta_D(D_p\otimes D_q)$.

## Approach

I checked the status first, then looked for the strongest statement that survives the failure of
tensorization. Classically, Polyanskiy–Wu (2017, Thm. 5 and Cor. 6) bound parallel channels by
the site-percolation probability $1-\prod_i(1-\eta_i)$. HRSF Lemma 3.9 gives the same bound when
one factor is a quantum erasure channel. The classical proof conditions on the output of one
channel. That step is legitimate exactly when that output is classical, which suggests the
qc-factor theorem below. For lower bounds I extend the repetition argument of
`2026-12-12-codex-new-r1-e.md` (Claim 3) to products of *different* channels.

Notation: $\eta(\cdot)=\eta_D(\cdot)$ is the catalog's global Umegaki coefficient (natural log
throughout). $c(\mathcal N)$ is the codex attempt's restriction of the supremum to commuting input
pairs. A qc channel is $\mathcal M(X)=\sum_b \operatorname{Tr}(E_bX)\,|b\rangle\langle b|$ for a
POVM $\{E_b\}$. A classical channel $W$ is embedded as $X\mapsto\sum_{x,y}W(y|x)\langle
x|X|x\rangle|y\rangle\langle y|$.

## Claims

1. **[proved]** *(Status.)* The catalog identity is false, and was already false in the published
   literature before 2026: HRSF, *Quantum* 6, 862 (2022), Lemma 3.10, gives
   $\eta(\mathcal E_\varepsilon^{\otimes n})=1-\varepsilon^n$. The witness in their (3.33) uses only
   diagonal states, so the classical $\mathrm{BEC}_{1/2}^{\otimes2}$ already gives $3/4>1/2$. The
   "classical tensorization" line in the problem file holds for the *fixed product reference*
   coefficient $\eta_{\mathrm{KL}}(W,P_1\otimes P_2)$, not for the global coefficient. The
   fixed-product-reference quantum version is also false: Yu Cao, arXiv:2608.13204v2 (Oct 2026),
   Prop. 4, via Hastings-type channels. This confirms Claim 1 of the codex attempt.
2. **[proved]** *(Percolation bound with a qc factor.)* Let $\mathcal M$ be any qc channel and
   $\mathcal N$ any quantum channel (finite dimensions). Then
   $$\eta(\mathcal M\otimes\mathcal N)\le 1-\bigl(1-\eta(\mathcal M)\bigr)\bigl(1-\eta(\mathcal N)\bigr)
   =\eta(\mathcal N)+\bigl(1-\eta(\mathcal N)\bigr)\eta(\mathcal M).$$
3. **[proved]** For a classical channel $W$ embedded as above, $\eta_D(W)=\eta_{\mathrm{KL}}(W)$.
   Hence $\eta(W\otimes\mathcal N)\le 1-(1-\eta_{\mathrm{KL}}(W))(1-\eta(\mathcal N))$ for every
   quantum $\mathcal N$. More generally, if $\mathcal M$ is qc then
   $\eta(\mathcal M^{\otimes n}\otimes\mathcal N)\le 1-(1-\eta(\mathcal M))^n(1-\eta(\mathcal N))$.
4. **[proved]** *(Tightness.)* Let $\mathrm{BEC}_e$ be the classical erasure channel on an input
   alphabet of size at least 2, viewed as a qc channel. Then for every quantum channel
   $\mathcal N$
   $$1-e+e\,c(\mathcal N)\ \le\ \eta(\mathrm{BEC}_e\otimes\mathcal N)\ \le\ 1-e+e\,\eta(\mathcal N).$$
   So Claim 2 holds with equality whenever $c(\mathcal N)=\eta(\mathcal N)$. This includes every
   classical, cq and unital qubit channel. For example, $\eta(\mathrm{BEC}_e\otimes D_p)=1-e+e(1-p)^2$.
5. **[proved]** *(Odds-additive lower bound.)* Let $\mathcal N_1,\dots,\mathcal N_k$ be unital
   qubit channels with Bloch matrices $T_i$, and let $g_i=\|T_i\|_{\mathrm{op}}^2=\eta(\mathcal N_i)$
   (Hiai–Ruskai Thm. 6.1). If some $g_i=1$ then $\eta(\bigotimes_i\mathcal N_i)=1$. Otherwise,
   with $S=\sum_i g_i/(1-g_i)$,
   $$\eta\Bigl(\bigotimes_{i=1}^k\mathcal N_i\Bigr)\ \ge\ \frac{S}{1+S},\qquad\text{i.e.}\qquad
   \frac{\eta(\otimes_i\mathcal N_i)}{1-\eta(\otimes_i\mathcal N_i)}\ \ge\ \sum_i\frac{\eta(\mathcal N_i)}{1-\eta(\mathcal N_i)}.$$
   The same holds for classical BSCs, with $g_i=(1-2\delta_i)^2$. For $k$ copies of one channel this
   is the codex attempt's bound $f_k(\eta)=k\eta/(1+(k-1)\eta)$.
6. **[heuristic]** *(Numerical evidence.)* For two qubit depolarizing channels,
   $\eta(D_p\otimes D_q)=S/(1+S)$ with $g=(1-p)^2,(1-q)^2$: there is no entanglement gain over the
   classical BSC pair. The best ratios found approach $S/(1+S)$ from below to within
   $5\cdot10^{-5}$ in 4 of 5 parameter pairs and to $2.4\cdot10^{-3}$ in the fifth ($D_{0.1}\otimes D_{0.6}$), and never exceed it. Classically,
   $\eta_{\mathrm{KL}}(\mathrm{BSC}_{\delta_1}\otimes\mathrm{BSC}_{\delta_2})=S/(1+S)$ to 6 digits
   in 4 pairs. For $n\ge3$ copies the classical value strictly exceeds the odds value
   (e.g. $0.8988>0.8421$ for $\mathrm{BSC}_{0.1}^{\otimes3}$), consistent with Polyanskiy–Wu (41).
   So the codex bound $f_n$ is not tight for $n\ge3$.
7. **[proved]** *(Obstruction.)* The classical proof of the percolation bound uses the
   conditional SDPI $I(U;B_2|B_1)\le\eta(\mathcal N_2)\,I(U;A_2|B_1)$. This fails when $B_1$ is
   quantum. Take $U$ a uniform bit, $\omega_u$ on $A_2B_1$ equal to the Bell states
   $\Phi^+,\Phi^-$, and $\mathcal N_2=D_{1/2}$. Then $I(U;A_2|B_1)=1$ bit, while
   $I(U;B_2|B_1)=\tfrac58\log_2 5-\tfrac34\log_2 3\approx0.2625>\tfrac14=\eta(D_{1/2})$ bits.
   Numerically the violation ratio reaches $1/3$ at $p=1/2$.
8. **[conjectural]** *(Quantum percolation.)* For all finite-dimensional quantum channels,
   $\eta(\mathcal N_1\otimes\mathcal N_2)\le1-(1-\eta(\mathcal N_1))(1-\eta(\mathcal N_2))$.
   Claim 7 shows that any proof must use $\eta(\mathcal N_1)<1$ beyond plain conditioning. Searches
   over two-qubit products of depolarizing and amplitude-damping channels found no violation.

## Details

**Claim 1.** I read HRSF Lemmas 3.8–3.11 and (3.56) in the arXiv author version 2011.05949
(text-extracted). Lemma 3.10's witness is $\rho_{UA^n}=\tfrac12\sum_u|u\rangle\langle u|\otimes|u\rangle\langle
u|^{\otimes n}$, which is diagonal. In divergence form: $\rho=\delta_{00}$ and
$\sigma=\tfrac12(\delta_{00}+\delta_{11})$ through $\mathrm{BEC}_e^{\otimes2}$. Every output in
which at least one symbol survives has likelihood ratio 2, and the all-erased output has ratio 1.
Hence $D(\rho W\|\sigma W)=(1-e^2)\log2=(1-e^2)D(\rho\|\sigma)$, which is more than
$(1-e)D(\rho\|\sigma)$. Polyanskiy–Wu (arXiv 1508.06025, (39)–(41)) show
$\eta_{\mathrm{KL}}(\mathrm{BSC}_\delta^{\otimes n})\to1$ exponentially, so classical global
non-tensorization is standard. Their tensorization statement is for a fixed product input law.
Cao's Prop. 4 (read in arXiv v2) is about $\eta(\mathcal N\otimes\bar{\mathcal N},\hat\sigma\otimes\hat\sigma)$.

**Claim 2.** Let $D(\rho\|\sigma)<\infty$ on $A_1A_2$. Put
$\tilde\rho_b=\operatorname{Tr}_{A_1}[(E_b\otimes I)\rho]$, $p_b=\operatorname{Tr}\tilde\rho_b$,
$\rho_b=\tilde\rho_b/p_b$, and similarly $\tilde\sigma_b,q_b,\sigma_b$. Let
$\omega^\rho=(\mathcal M\otimes\mathrm{id})(\rho)=\sum_b|b\rangle\langle b|\otimes\tilde\rho_b$ on
$B_1A_2$. By data processing, $D(\omega^\rho\|\omega^\sigma)\le D(\rho\|\sigma)<\infty$. So for
every $b$ with $p_b>0$ we have $q_b>0$ and $\operatorname{supp}\rho_b\subseteq\operatorname{supp}\sigma_b$.
Relative entropy of block-diagonal operators is the sum over blocks, which gives the chain rules
$$D(\omega^\rho\|\omega^\sigma)=D(p\|q)+\sum_b p_bD(\rho_b\|\sigma_b),\qquad
D\bigl((\mathcal M\otimes\mathcal N)\rho\,\|\,(\mathcal M\otimes\mathcal N)\sigma\bigr)
=D(p\|q)+\sum_b p_bD(\mathcal N\rho_b\|\mathcal N\sigma_b).$$
Each term satisfies $D(\mathcal N\rho_b\|\mathcal N\sigma_b)\le\eta(\mathcal N)D(\rho_b\|\sigma_b)$.
This is the definition when $0<D(\rho_b\|\sigma_b)<\infty$. When it is $0$, $\rho_b=\sigma_b$ and
both sides vanish. Hence
$$D_{\rm out}\le(1-\eta_2)D(p\|q)+\eta_2D(\omega^\rho\|\omega^\sigma)
\le(1-\eta_2)\eta_1D(\rho_{A_1}\|\sigma_{A_1})+\eta_2D(\rho\|\sigma)\le\bigl[1-(1-\eta_1)(1-\eta_2)\bigr]D(\rho\|\sigma).$$
Here $p=\mathcal M(\rho_{A_1})$ and $q=\mathcal M(\sigma_{A_1})$. I used $1-\eta_2\ge0$, the
definition of $\eta_1=\eta(\mathcal M)$ (with the same zero-case remark), and data processing under
the partial trace. Divide by $D(\rho\|\sigma)$ and take the supremum. ∎ (For the erasure factor,
HRSF Lemma 3.9 is the analogous statement. Erasure output is not classical, so neither result
contains the other.)

**Claim 3.** Write $\Delta$ for dephasing in the input basis. Then $W=W\circ\Delta$ and
$D(\Delta\rho\|\Delta\sigma)\le D(\rho\|\sigma)$. So every quantum input pair has ratio at most the
ratio of its dephased (classical) pair, and $\eta_D(W)=\eta_{\mathrm{KL}}(W)$. Products of qc
channels are qc, so the $n$-fold statement follows by induction: apply Claim 2 with
$\mathcal M\leftarrow\mathcal M$ and $\mathcal N\leftarrow\mathcal M^{\otimes(n-1)}\otimes\mathcal N$. ∎

**Claim 4.** The upper bound is Claim 2 with $\eta(\mathrm{BEC}_e)=1-e$. The lower bound
reuses the codex construction (its Claim 2 for the quantum erasure). By the binary reduction there
(Ordentlich–Polyanskiy polytope argument, checked: two linear constraints give vertices with at
most two nonzeros; the input divergence $\sum_ir_iq_i\log r_i$ is linear in $q$, and the output
divergence is jointly convex), $c(\mathcal N)$ is a supremum over pairs
$\rho_0=\sum_{i=0,1}P_i\psi_i$ and $\sigma_0=\sum_iQ_i\psi_i$ with orthogonal pure $\psi_0,\psi_1$,
and $D(\rho_0\|\sigma_0)=D(P\|Q)$. Use the inputs $\rho=\sum_iP_i|i\rangle\langle i|\otimes\psi_i$
and $\sigma=\sum_iQ_i|i\rangle\langle i|\otimes\psi_i$, so $D(\rho\|\sigma)=D(P\|Q)$. The output is
block diagonal. In each unerased block $i$ the $\mathcal N$-outputs coincide, which contributes
$(1-e)D(P\|Q)$. The erased block contributes $e\,D(\mathcal N\rho_0\|\mathcal N\sigma_0)$. So the
ratio is $1-e+e\cdot D(\mathcal N\rho_0\|\mathcal N\sigma_0)/D(\rho_0\|\sigma_0)$; take the
supremum. The cases with $c=\eta$ (cq and unital qubit channels) are proved in the codex attempt,
Claim 2. For classical channels, $c=\eta$ by Claim 3. ∎

**Claim 5.** Let $s_i=\|T_i\|$, and pick a unit vector $v_i$ with $T_iv_i=s_iu_i$, where $|u_i|=1$.
Restrict each input to states diagonal in the $\pm v_i$ basis. The outputs are
$\tfrac12(I\pm s_iu_i\cdot\vec\sigma)$, which commute, so the restriction is
$\mathrm{BSC}_{\delta_i}$ with $1-2\delta_i=s_i$. Restricting the supremum gives
$\eta(\otimes\mathcal N_i)\ge\eta_{\mathrm{KL}}(\otimes_i\mathrm{BSC}_{\delta_i})$. Precompose with
the copy map $u\mapsto(u,\dots,u)$; precomposition cannot increase $\eta$. This gives the channel
$U\mapsto Y^k$ with conditionally independent $Y_i$. For a fixed input law,
$\eta_{\mathrm{KL}}\ge\eta_{\chi^2}(\cdot,P_U)=\rho_m^2(U;Y^k)$ (local expansion of KL; standard,
e.g. Polyanskiy–Wu). Take $U$ to be a uniform bit and $Z_i=\mathbb E[U|Y_i]-\mathbb EU$. Then
$\operatorname{Cov}(Z_i,U)=\operatorname{Var}Z_i=g_i\operatorname{Var}U$ with $g_i=s_i^2$. Since $U$
is binary, $\mathbb E[Z_i|U]=g_i(U-\mathbb EU)$, so conditional independence gives
$\mathbb E Z_iZ_j=g_ig_j\operatorname{Var}U$ for $i\ne j$. Hence
$$\rho_m^2(U;Y^k)\ \ge\ \sup_\alpha\frac{(\alpha^\top g)^2}{\alpha^\top M\alpha}=g^\top M^{-1}g,\qquad
M=\operatorname{diag}(g_i(1-g_i))+gg^\top.$$
By Sherman–Morrison, with $S=g^\top\operatorname{diag}(g_i(1-g_i))^{-1}g=\sum_i g_i/(1-g_i)$, this
equals $S-S^2/(1+S)=S/(1+S)$. If some $g_i=1$, then $\eta(\mathcal N_i)=1$ and Lemma 3.8 of HRSF
gives $\eta=1$. ∎

**Claim 6.** Numerical, reproducible; see Verification.

**Claim 7.** $\omega_u$ has $B_1$-marginal $I/2$ for both $u$, so $I(U;B_1)=0$ and
$I(U;A_2|B_1)=I(U;A_2B_1)=1$ bit. Applying $D_{1/2}$ to $A_2$ gives
$\tfrac12\Phi^\pm+\tfrac18 I_4$, with spectrum $(5/8,1/8,1/8,1/8)$. Their average has spectrum
$(3/8,3/8,1/8,1/8)$, and $I(U;B_1)$ is still $0$. So
$I(U;B_2|B_1)=H(\text{avg})-H(\omega'_u)=(3-\tfrac34\log_23)-(3-\tfrac58\log_25)$. This exceeds
$1/4$ iff $5\log_25-6\log_23>2$, i.e. iff $5^5/3^6=3125/729>4$, which is true. ∎ The same Bell
family gives ratio $>(1-p)^2$ for all $p\in(0.3503,1)$ (root found numerically; positivity checked on a grid). For $p=0.3$, random search still finds
$0.576>0.49$.

## Verification

The proofs of Claims 2–5 and 7 were checked by hand. Edge cases: zero-probability blocks,
$D(\rho_b\|\sigma_b)=0$, and $g_i=1$. Numerics, all in this directory, use natural log and run in
under 3 minutes each. They give lower bounds only, never upper bounds:

- `percolation_numerics.py 0 30` (seed 0, 30 L-BFGS-B restarts per pair, with random, repetition
  and Bell starts). Single-qubit checks reproduce $(1-p)^2$ to 6 digits. Best ratios
  (value / odds $S/(1+S)$ / percolation):
  - $D_{.5}^{\otimes2}$: 0.399993 / 0.400000 / 0.4375
  - $D_{.3}^{\otimes2}$: 0.657705 / 0.657718 / 0.7399
  - $D_{.7}^{\otimes2}$: 0.165132 / 0.165138 / 0.1719
  - $D_{.3}\otimes D_{.7}$: 0.514448 / 0.514489 / 0.5359
  - $D_{.1}\otimes D_{.6}$: 0.814258 / 0.816636 / 0.8404
  - $A_{.3}^{\otimes2}$: 0.909393, below the percolation value 0.9456 computed from the numerical
    single-copy value 0.76676.
  - $A_{.6}\otimes D_{.5}$: 0.567057, below 0.6285.

  The amplitude-damping percolation values use numerical lower bounds for $\eta(A_\gamma)$, so for
  them "no violation" is weaker evidence.
- `odds_and_obstruction_numerics.py 1`, Part A: classical global $\eta_{\mathrm{KL}}$ via
  $\sup_P s_2^2$ over 200 Nelder–Mead restarts. The classical BSC pairs (0.1,0.1), (0.2,0.2),
  (0.1,0.3) and (0.25,0.05) match $S/(1+S)$ to 6 digits. Part B: conditional-SDPI ratio over 40
  restarts: $p=0.3$: 0.5764 > 0.49; $p=0.5$: 0.3333 > 0.25; $p=0.8$: 0.0667 > 0.04.
- `bsc_powers_numerics.py`: classical $\mathrm{BSC}_\delta^{\otimes n}$ for $n=2,3,4$. At $n=2$ the
  value equals the odds value. At $n\ge3$ it exceeds it, e.g. $\delta=0.1$: 0.8988 vs 0.8421
  ($n=3$) and 0.9368 vs 0.8767 ($n=4$). All values stay below percolation.

The numerics do not establish Claim 6 or Claim 8 as theorems. Each is a supremum over a
non-compact domain that is approached only in limits, so the optimizer underestimates it.

**Lean.** The problem has `lean_status: pending` and no frozen statement. No Lean module was
written: the repository has no Umegaki relative-entropy layer to state Claim 2 against, and the
only finite arithmetic ($3125/729>4$) is trivial.

## Dead ends

- **Conditional SDPI with quantum side information** (the classical Polyanskiy–Wu route to
  Claim 8): fails by Claim 7, even with $\mathcal N_1=\mathrm{id}$. A proof of quantum percolation
  must use the contraction of $\mathcal N_1$ inside the conditioning step, not only after it.
- **Odds additivity as the general law:** it fails classically for three or more copies
  (Claim 6, Polyanskiy–Wu (41)). The uniform-prior repetition family is optimal only for pairs in
  the tested cases.
- **The odds formula for amplitude damping:** Claim 5 needs commuting binary restrictions
  maximized at a common prior. For $A_{0.6}\otimes D_{0.5}$ the formal value 0.5749 is *not* reached
  numerically (best 0.5671), so I make no claim there.
- I did not extend Claim 2 to entanglement-breaking factors. Writing $\mathcal M=\mathcal
  P\circ\mathcal M_{qc}$ only gives a bound in terms of $\eta(\mathcal M_{qc})\ge\eta(\mathcal M)$,
  which is weaker.

## References

- Prior attempt: `2026-12-12-codex-new-r1-e.md`. Its Claim 1 is confirmed. Its Claims 2–3 are
  reused (binary reduction, $c=\eta$ cases, repetition bound) and its Claim 3 is generalized here
  to heterogeneous products. Claim 6 above adds that its $f_n$ bound is not tight for $n\ge3$.
- C. Hirche, C. Rouzé, D. Stilck França, "On contraction coefficients, partial orders and
  approximation of capacities for quantum channels," *Quantum* 6, 862 (2022); read in the arXiv
  author version 2011.05949, Lemmas 3.8–3.12 and (3.23), (3.56).
- Y. Polyanskiy, Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks,"
  in *Convexity and Concentration*, IMA Vol. 161, Springer, 2017; read in arXiv 1508.06025:
  Thm. 5, Cor. 6, (39)–(41), Table 1.
- Y. Cao, "Counterexamples to the tensorization property of strong data processing inequalities
  for quantum divergences," arXiv:2608.13204v2 (Oct 2026), Prop. 4 and Sect. 4.
- F. Hiai, M. B. Ruskai, "Contraction coefficients for noisy quantum channels," *J. Math. Phys.*
  57, 015211 (2016), Thm. 6.1 (via HRSF Lemma 3.12).
- **Novelty check.** I searched the web for quantum SDPI with tensor products and
  percolation/Bayesian-network bounds, for "contraction coefficient" with product channels, and
  for the HGNW/Cao 2026 preprints. I also searched the HRSF and Cao texts for "percolat",
  "tensoriz" and "upper bound". I found the classical percolation bound (PW) and the erasure case
  (HRSF Lemma 3.9), but no qc⊗quantum percolation bound, no heterogeneous odds bound, and no
  conditional-SDPI counterexample. I could not confirm that arXiv:2608.27171 (cited by the codex
  attempt) exists. No priority claim beyond these checks.
- **Problem-file text now outdated:** the "Classical tensorization" bullet (true only for fixed
  product reference), the summary sentence "for classical channels the coefficient of two
  parallel channels is the larger of the two", the status (settled negatively by HRSF 2022), and
  the missing Cao 2026 reference.
