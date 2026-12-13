---
problem: regularized-relative-entropy-entanglement-additivity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not settle full additivity of $E_R^\infty$. I independently checked the two claims of
`2026-12-12-codex-new-r1-b.md`. I found no error, and both its arguments hold for **joint**
states $z$, not only products. I then add a symmetry-free "peeling" certificate: a separable
test operator $K$ with $\max_{\sigma\in\mathrm{SEP}}\operatorname{Tr}K\sigma\le1$ gives
$E(z)\ge E(z_{A'B'})+\operatorname{Tr} z_{AB}\log K$ for every joint state $z$. As a corollary,
isotropic states with $F\le (d+1)/(2d)$ and two-qubit Bell-diagonal states with
$\lambda_1\le 3/4$ satisfy one-slot strong superadditivity for both $E_R$ and $E_R^\infty$. I
also note that the Rubboli–Tomamichel single-copy results already give regularized additivity
whenever one factor lies in their classes. This is missing from the problem file. Finally, I
show that the conjugate-pair crux of the codex reduction is not settled by local Cliffords for
qudit Bell-diagonal states. PPT numerics for qutrits show no conjugation effect at two copies.

## Approach

Write $E=E_R$, $e=E_R^\infty$, logs base 2, and
$h(X)=\max_{\sigma\in\mathrm{SEP}}\operatorname{Tr}X\sigma$. All tensor products are cut as
(all Alice systems):(all Bob systems).

The codex attempt reduces additivity inside its "eligible" class to the conjugate-pair identity
$e(r\otimes\bar r)=2e(r)$. Its Claim 2 bounds $E$ of a joint state by measuring the Werner
sectors of one slot. I generalize that sector measurement to an arbitrary positive operator $K$.
This isolates the condition that matters: Bob's and Alice's remaining systems must see only a
sub-normalized separable operator after the measurement.

## Claims

1. **[proved]** *Independent check of the codex attempt.* I re-derived the reflection inequality
   $h(X\otimes Y)^2\le h(X\otimes\bar X)\,h(Y\otimes\bar Y)$ and the sector-count/padding bound
   $-\log h(T_n\otimes\bar T_n)\ge n\,e(r\otimes\bar r)-o(n)$ for eligible $r$. I also
   re-derived the separable domination lemma behind Claim 2 for $t\le 1/(d-1)$. I found no error.
   I note explicitly that codex Claim 1 is a **strong superadditivity** statement: for Werner
   (or other eligible, LU-self-conjugate) marginals $r,s$, $e(z)\ge e(r)+e(s)$ for every joint
   state $z$ with those marginals. The sharpness construction in codex Claim 2 ($W_x\otimes W_1$
   for $x>1/(d-1)$) I checked only for the sector probabilities, not line by line.
2. **[proved]** *Peeling certificate.* Let $z$ be a state on $AA'{:}BB'$ with marginals
   $r=z_{AB}$ and $s=z_{A'B'}$. Let $K>0$ on $AB$ be *admissible*: for every separable $\sigma$
   on $AA'{:}BB'$ (any $A',B'$), $\Phi_K(\sigma):=\operatorname{Tr}_{AB}[(K\otimes I)\sigma]
   \le\tau$ for some $\tau\in\operatorname{cone}\mathrm{SEP}(A'{:}B')$ with
   $\operatorname{Tr}\tau\le1$. Then
   $$E(z)\ge E(s)+\operatorname{Tr} r\log K .$$
   If $K_k$ is admissible on $(AB)^{\otimes k}$, then
   $e(z)\ge e(s)+\tfrac1k\operatorname{Tr} r^{\otimes k}\log K_k$.
   **Sufficient condition:** $K\in\operatorname{cone}\mathrm{SEP}(A{:}B)$ and $h(K)\le1$.
3. **[proved]** *Commuting-optimizer corollary.* Suppose $r$ commutes with some optimizer
   $\sigma_r\in\arg\min_{\mathrm{SEP}}D(r\|\cdot)$, and $K_r:=r\sigma_r^{-1}$ (on
   $\operatorname{supp}\sigma_r$) is a separable operator. Then for every joint $z$ with
   $z_{AB}=r$:
   $$E(z)\ge E(r)+E(z_{A'B'}),\qquad e(z)\ge E(r)+e(z_{A'B'}).$$
   In particular $e(r)=E(r)$, and $r$ is additive (single-copy and regularized) with every
   partner.
4. **[proved]** *Examples of Claim 3.* (a) Isotropic states
   $r_F=F\Phi_d+(1-F)(I-\Phi_d)/(d^2-1)$ with $1/d\le F\le (d+1)/(2d)$. (b) Two-qubit
   Bell-diagonal states with largest weight $\lambda_1\le 3/4$. (c) Werner states with
   $x\le 1/d$. Case (c) is subsumed by codex Claim 2, which reaches $x\le1/(d-1)$ by a finer,
   state-dependent domination.
5. **[proved]** *Regularized additivity from known single-copy results.* Rubboli and Tomamichel
   prove that for every state $\rho$, $E(\rho\otimes\omega)=E(\rho)+E(\omega)$ whenever
   $\omega$ is pure, maximally correlated, GHZ, two-qubit Bell-diagonal, isotropic, or
   generalized Dicke. For such $\omega$ and every $\rho$,
   $e(\rho\otimes\omega)=e(\rho)+e(\omega)$ and $e(\omega)=E(\omega)$.
6. **[proved]** *Lower bound on the conjugate-pair quantity.* For every state $r$,
   $c(r):=e(r\otimes\bar r)/2\ge E_D(r)\ge\max\{I(A\rangle B)_r,I(B\rangle A)_r\}$. Hence by codex
   Claim 1, an eligible $r$ with $e(r)=E_D(r)$ satisfies $c(r)=e(r)$. Such an $r$ is then
   additive (and strongly superadditive) with every eligible partner $s$ having $c(s)=e(s)$.
7. **[proved]** *Clifford obstruction for qudit Bell-diagonal states.* For $d\ge3$, qudit
   Bell-diagonal states are eligible in the codex sense. Complex conjugation acts on Bell labels
   as $(a,b)\mapsto(a,-b)$, which is anti-symplectic. So $\bar r$ is generally not
   local-Clifford-equivalent to $r$, and the codex "LU self-conjugate" route does not cover this
   class. On the other hand, $\bar r$ is local-Clifford-equivalent to the party-swapped state
   $FrF$. The conjugate-pair question for this class is therefore $e(r\otimes FrF)=2e(r)$.
8. **[heuristic]** *Numerics, PPT relaxation.* The test states were 14 qutrit Bell-diagonal
   states with $p\ne p\circ J$, including 8 with negative hashing value. For all of them,
   $E_{\mathrm{PPT}}(r\otimes r)=E_{\mathrm{PPT}}(r\otimes\bar r)=2E_{\mathrm{PPT}}(r)$ to solver
   accuracy ($\le 2\times10^{-7}$). So no conjugation effect appears at the PPT, two-copy level.
   This says nothing about SEP or about regularization.

## Details

**1. Checks of the codex attempt.**
*Reflection.* For unit $|a\rangle\in A_1A_2$ and $|b\rangle\in B_1B_2$, the vector
$|a\rangle|b\rangle$ is $\operatorname{vec}(M)$ with $M=\alpha\otimes\beta$, where
$\alpha:A_2\to A_1$ and $\beta:B_2\to B_1$ have unit Hilbert–Schmidt norm. Then
$\langle X\otimes Y\rangle=\operatorname{Tr}XM\bar YM^\dagger$. Write $M=UDV^\dagger$ as a
tensor product of thin SVDs. Hilbert–Schmidt Cauchy–Schwarz on $D^{1/2}U^\dagger XUD^{1/2}$ and
$D^{1/2}V^\dagger\bar YVD^{1/2}$ gives
$\operatorname{Tr}(XNXN)\cdot\operatorname{Tr}(\bar YN'\bar YN')$, where
$N=UDU^\dagger=N_A\otimes N_B$ and $N'=VDV^\dagger$. Also
$\operatorname{Tr}XNXN=\langle\operatorname{vec}N|X\otimes\bar X|\operatorname{vec}N\rangle$,
and $\operatorname{vec}N=\operatorname{vec}N_A\otimes\operatorname{vec}N_B$ is a unit product
vector across $A_1A_1'{:}B_1B_1'$. This step is checked pointwise by `reflection_check.py`: the
maximum ratio over 2000 random trials is $0.9345<1$.

*Sector counting.* I re-traced every step:
- The per-copy twirl is self-adjoint and fixes each $P_i$, so it preserves both separability and
  the test value.
- With $N=n+\lceil n^{3/4}\rceil$, padding by $N-n$ maximally mixed copies works for large $n$:
  $(N-n)p_i\gg N^{2/3}+n^{2/3}$, so every target-typical type dominates the chosen type.
- Mixing with $I/D^N$ makes the atypical contribution $O(N)\cdot o(1)$.
- $E(\rho^{\otimes N})\ge N e(\rho)$ holds by Fekete, since $E$ is subadditive on tensor powers.
- The union bound $I-T\otimes S\le (I-T)\otimes I+I\otimes(I-S)$ shows that only the marginals
  of $z$ matter.

So the argument proves $e(z)\ge c(r)+c(s)$ for every joint $z$.

*Claim 2 lemma.* With $\{|i\rangle\}$ diagonalizing Alice's reduced state of the pure product
vector, $K'=I-tF+t\sum_i|ii\rangle\langle ii|$ decomposes as follows. Take $t$ times the
fourth-root phase average of the projector onto $(|i\rangle+\zeta|j\rangle)(|i\rangle-\zeta|j\rangle)$
for each pair $i<j$. This contributes $t$ to the diagonal entries at $ii$, $jj$, $ij$, $ji$ and
$-t$ to the $ij,ji$ coherences, with no other entries. The remaining diagonal is
$1-(d-1)t\ge0$ on $ii$ and $1-t$ on $ij$. Moreover
$\operatorname{Tr}K'(\rho_A\otimes\rho_B)=1$, because the trace of the filtered $F$ and the
trace of the filtered $\sum_i|ii\rangle\langle ii|$ are both $\sum_i\|a_i\|^2\|b_i\|^2$. This is
correct.

**2. Proof of the peeling certificate.** Let $K=\sum_j\lambda_jP_j$ be the spectral
decomposition, with $\lambda_j>0$. Let $\sigma\in\mathrm{SEP}(AA'{:}BB')$. Apply the measurement
channel
$X\mapsto\sum_j|j\rangle\langle j|\otimes\operatorname{Tr}_{AB}[(P_j\otimes I)X]$ and use data
processing. Write $z_j,\sigma_j$ for the blocks. Then
$$D(z\|\sigma)\ge\sum_jD(z_j\|\sigma_j)=\sum_jD(z_j\|\lambda_j\sigma_j)+\sum_j\operatorname{Tr}(z_j)\log\lambda_j .$$
The last sum is $\sum_j\operatorname{Tr}(P_jr)\log\lambda_j=\operatorname{Tr}r\log K$. The first
sum is $D(\oplus_jz_j\|\oplus_j\lambda_j\sigma_j)$. By data processing under discarding the
register (valid for a positive, unnormalized second argument by scaling), it is at least
$D(s\|\Phi_K(\sigma))$. By admissibility and operator monotonicity of $\log$, this is at least
$D(s\|\tau)=D(s\|\hat\tau)-\log\operatorname{Tr}\tau\ge E(s)$, where
$\hat\tau=\tau/\operatorname{Tr}\tau\in\mathrm{SEP}$. Minimizing over $\sigma$ gives the claim;
infinite values are harmless.

*Regularized form.* $z^{\otimes n}$ has marginal $r^{\otimes k}$ on the first $k$ $AB$-blocks.
Apply the single-copy bound with "$A'B'$" equal to all remaining systems. Repeat
$\lfloor n/k\rfloor$ times. Finally use monotonicity of $E$ under discarding local subsystems to
reach $E(s^{\otimes n})$. Divide by $n$.

*Sufficient condition.* Take $K=\sum_m\mu_m|x_m\rangle\langle x_m|\otimes|y_m\rangle\langle y_m|$
with $\mu_m\ge0$, and a pure product vector $|a\rangle_{AA'}|b\rangle_{BB'}$. Then
$\Phi_K=\sum_m\mu_m\operatorname{Tr}_A[(|x_m\rangle\langle x_m|\otimes I)|a\rangle\langle a|]\otimes
\operatorname{Tr}_B[(|y_m\rangle\langle y_m|\otimes I)|b\rangle\langle b|]$. This is separable
on $A'{:}B'$, with trace $\operatorname{Tr}K(a_A\otimes b_B)\le h(K)\le1$. By convexity the
bound extends to all separable $\sigma$, and one can take $\tau=\Phi_K(\sigma)$.

**3. Commuting-optimizer corollary.** In the commuting case, first-order optimality of
$\sigma_r$ is
$\operatorname{Tr}\sigma\,r\sigma_r^{-1}\le1$ for all $\sigma\in\mathrm{SEP}$ (Rubboli–Tomamichel,
Theorem 4/Corollary 5 at $\alpha=z=1$). Hence $h(K_r)\le1$. Since $D(r\|\sigma_r)<\infty$, we have
$\operatorname{supp}r\subseteq\operatorname{supp}\sigma_r$. Put
$K_\varepsilon=(1-\varepsilon)K_r+\varepsilon I$. It is separable, positive definite, and
satisfies $h(K_\varepsilon)\le1$. Also
$\operatorname{Tr}r\log K_\varepsilon\ge\log(1-\varepsilon)+\operatorname{Tr}r(\log r-\log\sigma_r)
=\log(1-\varepsilon)+E(r)$; on the support of $r$, $K_\varepsilon\ge(1-\varepsilon)K_r$ and the
two commute. Apply Claim 2 and let $\varepsilon\to0$. Additivity with every partner follows
from this together with subadditivity. The regularized equality $e(r)=E(r)$ follows by taking
$z=r^{\otimes n}$.

**4. Examples.**
(a) The optimizer for $r_F$ is $r_{1/d}$ (Vollbrecht–Werner, Rains). This gives
$K=a\Phi_d+b(I-\Phi_d)$ with $a=Fd$ and $b=d(1-F)/(d-1)$. Then
$h(K)=b+(a-b)/d=1$, using $\max_{\text{prod}}\langle\Phi_d\rangle=1/d$. An isotropic operator
is separable iff its normalized $\Phi$-weight is at most $1/d$, which here means
$a\le b(d+1)$, i.e. $F\le(d+1)/(2d)$.
(b) Rubboli–Tomamichel give the optimizer weights $(1/2,\lambda_i/(2(1-\lambda_1)))$. This
gives $K=2\lambda_1\psi_1+2(1-\lambda_1)(I-\psi_1)$, which is LU-equivalent to case (a) with
$d=2$ and $F=\lambda_1$, so the condition is $\lambda_1\le3/4$.
(c) For $W_x$, $K=I-xF$. It is separable iff the Werner state $\propto I-xF$ has nonnegative
swap expectation, i.e. $x\le1/d$.

*What is new here.* Rubboli–Tomamichel prove product additivity for (a) and (b) at every
parameter value. Claims 2–4 instead give an inequality for **arbitrary joint** $z$, which is a
one-slot strong superadditivity, and they transfer it to $e$. I did not find this in the
sources listed below. Its range is limited: at $F>(d+1)/(2d)$, $K_r$ is not separable.

**5.** Peel $\omega$ one factor at a time:
$E(\rho^{\otimes n}\otimes\omega^{\otimes n})=E(\rho^{\otimes n})+nE(\omega)$, because each
intermediate state $\rho^{\otimes n}\otimes\omega^{\otimes m}$ is an allowed arbitrary partner.
Divide by $n$. Taking $\rho$ trivial gives $e(\omega)=E(\omega)$. (Rubboli–Tomamichel
Remark 2 states the $e=E$ part.)

**6.** Distill $r$ and $\bar r$ separately, so $E_D(r\otimes\bar r)\ge E_D(r)+E_D(\bar r)$.
Conjugation preserves LOCC protocols and targets up to conjugation, so $E_D(\bar r)=E_D(r)$. Also
$e\ge E_D$, since $E_R^\infty$ upper-bounds distillable entanglement, and the hashing bound
gives $E_D\ge I(A\rangle B)$.

**7.** Let $W_{ab}=X^aZ^b$ and $\Phi_{ab}=(W_{ab}\otimes I)\Phi$. Then
$\overline{\Phi_{ab}}=\Phi_{a,-b}$, because $\bar Z=Z^{-1}$. Local Cliffords act on labels by
$SL(2,\mathbb Z_d)=Sp(2,\mathbb Z_d)$, and $\operatorname{diag}(1,-1)$ has determinant $-1\ne1$
for $d\ge3$. Party swap sends
$\Phi_{ab}\mapsto(W_{ab}^T\otimes I)\Phi\propto\Phi_{-a,b}$. The composition is $-I$, which is
symplectic. Hence $\bar r\cong_{\mathrm{LC}}FrF$.

**8.** See `bell_diag_conj_ppt.py`, which uses $d=3$ and CLARABEL via cvxpy 1.9.4. The Weyl
twirl reduces the problem to a classical KL divergence over Bell weights $q$, with the constraint
$\sum_xq_x\Phi_x^{T_B}\succeq0$ (a $9\times9$ matrix for one copy, $81\times81$ for two). The
runs were:
- `python3 bell_diag_conj_ppt.py 0`: six states, including three structured ones such as
  $p=(0.7,0.3,0,\dots)$, so $\bar p=(0.7,0,0.3,\dots)$. The first of them sits at the
  hashing value $\log3-H(p)=0.7037$.
- `python3 bell_diag_conj_ppt.py sweep 1 8`: eight random states with $p_{00}\in[0.34,0.5]$, so
  $\log 3-H(p)<0$ and they are outside the hashing regime. All differences are
  $|E(r\otimes r)-E(r\otimes\bar r)|\le2\times10^{-7}$, with $E(r\otimes r)=2E(r)$.

This establishes only PPT-relaxed, two-copy behaviour for these 14 states.

## Verification

- Claims 1–4 and 6–7 were checked by hand as written above.
- The Cauchy–Schwarz step of the reflection inequality was checked numerically in
  `reflection_check.py` (seed 0, dimensions $2,3,3,2$, 2000 trials).
- Claim 8 is numerical, with code in this directory.
- No Lean: the problem has `lean_status: pending` and no frozen statement. No independent review.

## Dead ends

- **Peeling cannot by itself give full additivity.** Claim 2 bounds $E(z)$ for arbitrary joint
  $z$, so a regularized certificate with $\sup_k\frac1k\operatorname{Tr}r^{\otimes k}\log K_k=e(r)$
  would prove strong superadditivity of $e$ in that slot. That is strictly stronger than the
  problem. For Werner $x>1/(d-1)$ the single-copy optimum is exactly the codex value
  $L(x)<E(W_x)$, shown by the partner $W_1$. I did not compute multi-copy admissible operators.
  This requires the separable cone of $(U\otimes U)^{\otimes 2}$-invariant operators across
  $A_1A_2{:}B_1B_2$, which I did not finish.
- **Extending the codex reflection to arbitrary $s$.** Twirling only the $r$-slot leaves blocks
  $\operatorname{Tr}_{AB}[(P_i\otimes I)\sigma]$ that can be entangled, through entanglement
  swapping with an entangled sector $P_i$. So the $s$-slot cannot be bounded by $e(s)$ without a
  domination step, and that is exactly the obstruction in the first item.
- **A Clifford proof of $e(r\otimes\bar r)=2e(r)$ for qudit Bell-diagonal $r$** fails (Claim 7).
  No map $(x_1,x_2)\mapsto(x_1,Jx_2)$ or $(Jx_2,x_1)$ is symplectic on $\mathbb Z_d^4$.
- **PPT numerics as a probe** (Claim 8) show no signal. The PPT set for Bell-diagonal states
  appears too symmetric to separate $r\otimes r$ from $r\otimes\bar r$ at two copies.

## References

- Prior attempt: `2026-12-12-codex-new-r1-b.md` (checked; its Claims 1–2 are used and
  extended here).
- M. Rubboli and M. Tomamichel, "New additivity properties of the relative entropy of
  entanglement and its generalizations," arXiv:2211.12804v3 (2024). I read Theorems 4, 7, 9,
  Remark 2, §6.1–6.3 and Table 1. Their "Bell diagonal" class is two-qubit only, and Werner states
  are explicitly excluded.
- K. G. H. Vollbrecht and R. F. Werner, "Entanglement measures under symmetry," Phys. Rev. A
  64, 062307 (2001), arXiv:quant-ph/0010095 (isotropic/Werner optimizers).
- E. M. Rains, "Rigorous treatment of distillable entanglement," Phys. Rev. A 60, 179 (1999)
  (isotropic formula; $E_D\le E_R$).
- F. G. S. L. Brandão and M. B. Plenio, Commun. Math. Phys. 295, 791 (2010), arXiv:0710.5827.
  They state full additivity of $E_R^\infty$ as open.
- Novelty search: web searches for "regularized relative entropy of entanglement additivity
  different states", for "strong superadditivity relative entropy of entanglement isotropic
  Werner", and for the Rubboli–Tomamichel abstract. None returned the joint-$z$ statements of
  Claims 2–4 or the qudit Bell-diagonal observation of Claim 7. No priority claim beyond that.
