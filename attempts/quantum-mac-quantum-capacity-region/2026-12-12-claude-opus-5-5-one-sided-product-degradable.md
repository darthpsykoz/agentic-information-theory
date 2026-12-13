---
problem: quantum-mac-quantum-capacity-region
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For every degradable QMAC, the triple of Yard–Hayden–Devetak bounds at block length $n$ is
dominated by the sum of the per-use single-letter triples **whenever at least one sender's
block input density is a product across uses**. The other sender may entangle its uses
arbitrarily. So any gap between the capacity region of a degradable QMAC and its single-letter
region needs *both* senders to entangle across uses. A two-letter numerical search over four
degradable families found no such gap, and I conjecture that the regions of all degradable
QMACs are single-letter. I also independently checked the finite-length intercept formula in
Claim 2 of `2026-12-12-codex-new-r1-a.md`. The general problem, and the degradable case with
both senders entangled, remain open.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-a.md` (Claim 1) single-letterizes degradable QMACs
under an extra local-symmetry hypothesis. Twirling turns entangled block inputs into
sector-diagonal ones whose sector labels are leaked to the environment. Its Dead ends section
identifies the obstruction: a per-use marginal purification is not a subsystem of the block
reference. I asked how far one can get **without symmetry**. Two easy chain-rule bounds each
need only one of the two senders to be product across uses, and they fit together.

Notation (bits). Pure product encodings $\psi_{R_1A_1^n}\otimes\psi_{R_2A_2^n}$, Stinespring
isometry $V:A_1A_2\to BE$, and the pure output state $\sigma$ on $R_1R_2B^nE^n$. By purity, the
three YDH right-hand sides are
$$F_1=I(R_1\rangle B^nR_2)=H(R_1|E^n),\quad F_2=H(R_2|E^n),\quad F_{12}=I(R_1R_2\rangle B^n)=H(R_1R_2|E^n).$$
$\rho_{i,t}$ is sender $i$'s input marginal at use $t$. $f(t)=(f_1,f_2,f_{12})(t)$ is the one-use
triple for the product input $\rho_{1,t}\otimes\rho_{2,t}$, computed with any purifications.
Let $\mathcal T_1(\mathcal N)\subset\mathbb R^3$ be the set of one-use triples, and
$$\mathcal R^\star(\mathcal N)=\{q\in\mathbb R^2_{\ge0}: q_1\le\tau_1,\ q_2\le\tau_2,\ q_1+q_2\le\tau_{12}\text{ for some }\tau\in\overline{\operatorname{conv}}\,\mathcal T_1\}.$$

## Claims

1. **[proved]** *(Any QMAC.)* If sender 1's block density is a product, $\rho_1^{(n)}=\bigotimes_t\rho_{1,t}$,
   then $F_1\le\sum_t f_1(t)$. The same holds for sender 2.
2. **[proved]** *(Degradable QMAC.)* $F_{12}\le\sum_t f_{12}(t)$ for all product-across-senders
   block inputs. This is known: YDH §9 and Chou 2022 for the sum rate. It is restated because
   Claims 3–4 use it.
3. **[proved]** *(Degradable QMAC.)* If sender 2's block density is a product across uses, then
   $F_1\le\sum_t f_1(t)$, whatever sender 1's block input is. Symmetrically for $F_2$.
4. **[proved]** *(Main statement.)* Let $\mathcal N$ be degradable, and suppose at least one sender
   uses a block density that is a product across uses. Then the block triple satisfies
   $(F_1,F_2,F_{12})\le\sum_t f(t)$ componentwise. Hence its normalized pentagon lies in
   $\mathcal R^\star(\mathcal N)$, and $\mathcal R^\star(\mathcal N)\subseteq\mathcal C_Q(\mathcal N)$.
   In particular, restrict the YDH regularized formula to block inputs in which at least one
   sender's density is a product across uses (which sender may vary). Then the closed convex
   hull of the union of normalized pentagons is exactly the computable set
   $\mathcal R^\star(\mathcal N)$. A strict inclusion $\mathcal R^\star\subsetneq\mathcal C_Q$
   for a degradable QMAC needs block inputs in which *both* senders' densities are non-product
   across uses.
5. **[proved]** *(Direction reduction.)* For $\lambda_1\ge\lambda_2\ge0$, the support function of
   a pentagon with triple $\tau$ ($\tau\ge0$) is $\lambda_2\tau_{12}+(\lambda_1-\lambda_2)\min(\tau_1,\tau_{12})$.
   It does not involve $\tau_2$. So the boundary of $\mathcal C_Q$ in the directions
   $\lambda_1\ge\lambda_2$ is set by the pair $(F_1,F_{12})$ alone. For a degradable QMAC it can
   exceed $\mathcal R^\star$ there only if $F_1$ is superadditive. By Claims 1 and 3, that needs
   both senders entangled.
6. **[heuristic]** *(Numerics.)* Four degradable families were tested: random Hadamard QMACs with
   4 or 6 outcomes, and $(\mathrm{AD}\otimes\mathrm{AD})\circ U$ and
   $(\mathrm{AD}\otimes\mathrm{Deph})\circ U$ with Haar-random $U$. For every channel and weight
   $w\ge0$ tested, the two-use optimum $\tfrac12\max w\cdot(F_1,F_2,F_{12})$ with both senders
   free to entangle never exceeded the one-use optimum by more than $10^{-6}$. These are local
   searches, so they establish nothing rigorous.
7. **[conjectural]** For every degradable QMAC, $\mathcal C_Q(\mathcal N)=\mathcal R^\star(\mathcal N)$.
   If true, this would give a computable formula for the whole degradable class, extending
   Claim 1 of `2026-12-12-codex-new-r1-a.md` by dropping its symmetry hypothesis.

## Details

**1.** Write $R_1=R_{1,1}\cdots R_{1,n}$, with $R_{1,t}$ purifying $\rho_{1,t}$. This is allowed
because all purifications are related by an isometry on the reference, which leaves every
$F_S$ unchanged. By the chain rule and strong subadditivity,
$$H(R_1|E^n)=\sum_t H(R_{1,t}|R_{1,<t}E^n)\le\sum_t H(R_{1,t}|E_t).$$
The state of $R_{1,t}E_t$ depends only on $\psi_{R_{1,t}A_{1,t}}$ and on sender 2's marginal
$\rho_{2,t}$, because the other uses act on other systems. So it is exactly the one-use state,
and $H(R_{1,t}|E_t)=f_1(t)$. Degradability is not needed.

**2.** $F_{12}=H(B^n)-H(E^n)$. For two uses,
$[H(B_1)+H(B_2)-H(B_1B_2)]-[H(E_1)+H(E_2)-H(E_1E_2)]=I(B_1{:}B_2)-I(E_1{:}E_2)\ge0$
by data processing under the local degrading maps $\mathcal D\otimes\mathcal D$. Induction on
$n$ gives the rest. The use-$t$ marginal input is $\rho_{1,t}\otimes\rho_{2,t}$.

**3.** Two identities hold for every state:
$$I(R_1\rangle B R_2)=I(R_1R_2\rangle B)-I(R_2\rangle B),$$
since both sides equal $H(R_2B)-H(R_1R_2B)$. The second is $I(R_2\rangle B)=-H(R_2|B)$. At
block length, $F_1=F_{12}-I(R_2\rangle B^n)$. If $R_2=R_{2,1}\cdots R_{2,n}$ with product
purifications, then $H(R_2|B^n)\le\sum_tH(R_{2,t}|B_t)$ by the chain rule and strong
subadditivity, as in step 1. Each $R_{2,t}B_t$ is the one-use state. Combining with Claim 2,
$$F_1\le\sum_t f_{12}(t)+\sum_t H(R_{2,t}|B_t)=\sum_t\big[f_{12}(t)-I(R_{2,t}\rangle B_t)\big]=\sum_t f_1(t),$$
where the last equality is the same identity at one use.

**4.** Say sender 1 is product. Claim 2 gives the bound on $F_{12}$. Claim 1 bounds $F_1$
(sender 1 product). Claim 3 for $F_2$, with the roles exchanged, needs sender 1 product, which
holds. If sender 2 is product, use Claim 3 for $F_1$ and Claim 1 for $F_2$. The pentagon
constraints are monotone in the triple, and $\frac1n\sum_tf(t)\in\operatorname{conv}\mathcal T_1$.
So the normalized block pentagon lies in $\mathcal R^\star$. $\mathcal R^\star$ is convex,
because averaging rate pairs and triples keeps the linear constraints. So convex hulls of such
pentagons also stay inside.

For $\mathcal R^\star\subseteq\mathcal C_Q$, use the time-sharing argument in Claim 1 of
`2026-12-12-codex-new-r1-a.md`. A schedule of independent one-use inputs with rational
frequencies has a triple equal to the corresponding average, because all entropies add on
tensor products. Its pentagon is a block pentagon. Then take closures. YDH require their
inequalities to be strict, and the codex file handles that edge case. Such schedules are
product inputs for both senders, so the one-sided-product region equals $\mathcal R^\star$.

$\mathcal R^\star$ is computable to any accuracy. The triple map on pairs of one-use densities
has an explicit modulus of continuity from the Fannes–Audenaert/Alicki–Fannes–Winter bounds.
By Carathéodory, at most four triples are needed in $\mathbb R^3$. So finite grids give
inner and outer approximations within any $\varepsilon$, as in the effectiveness paragraph of
codex Claim 1.

**5.** Maximize $\lambda\cdot q$ over the pentagon with $\tau\ge0$. Strong subadditivity gives
$\tau_{12}\le\tau_1+\tau_2$, since $H(R_1R_2|E)\le H(R_1|E)+H(R_2|E)$. The greedy point
$q_1=\min(\tau_1,\tau_{12})$, $q_2=\tau_{12}-q_1$ is feasible, because
$\tau_{12}-\tau_1\le\tau_2$. It is optimal for $\lambda_1\ge\lambda_2$ by the usual polymatroid
argument. Its value is the stated expression. $\mathcal C_Q$ is convex and closed, so it is
determined by its support function. For $\lambda\ge0$ that function is the supremum over $n$ of
the normalized block pentagon supports, since the convex hull adds nothing to a support
function.

Suppose the block pair satisfies $(F_1,F_{12})\le\sum_t(f_1,f_{12})(t)$. Then the block
support is at most $n$ times the value at an average of one-use triples, which is at most $n$
times the support of $\mathcal R^\star$. Here the function
$\tau\mapsto\lambda_2\tau_{12}+(\lambda_1-\lambda_2)\min(\tau_1,\tau_{12})$ is monotone, and it
is evaluated at a point of $\operatorname{conv}\mathcal T_1$. $F_{12}$ is always
subadditive. Hence only superadditivity of $F_1$ can enlarge the region in these directions.

Note on signs. For a degradable QMAC every $F_S$ is nonnegative. Each $F_S$ is the coherent
information of a degradable channel: $A_1^n\to B^nR_2$, $A_2^n\to B^nR_1$, or the joint
channel. For a pure state on $RBE$ with $E$ degraded from $B$, we have
$I(R\rangle B)=\tfrac12[I(R{:}B)-I(R{:}E)]\ge0$. So the hypothesis $\tau\ge0$ in Claim 5 holds
automatically. For non-degradable QMACs, $F_S<0$ is possible. Only Claim 1 and the
componentwise monotonicity are used there.

**6.** Code: [`qmac_triples.py`](qmac_triples.py) computes the triples exactly from the
Stinespring tensor for one and two uses. [`search_two_letter.py`](search_two_letter.py) runs
the search.

Parameters: the command was `python3 search_two_letter.py 7 4` (seed 7, up to 4 channels per
family). The weights were $(1,0,0)$, $(0,1,0)$, $(1,1,0)$, $(1,0,1)$, $(2,1,0)$, $(1,2,0)$,
$(1,1,1)$ and three Dirichlet(1,1,1) draws. The one-use optimum used 12 random L-BFGS-B
restarts. The two-use optimum used 4 restarts over arbitrary $4\times4$ densities for each
sender, with Cholesky-type parametrization $AA^\dagger/\operatorname{tr}$.

Families:
- Hadamard QMACs $V|\psi\rangle=\sum_k\langle m_k|\psi\rangle|k\rangle_B|\phi_k\rangle_E$
  ("had4": orthonormal Haar basis, qubit $\phi_k$; "had6": 6-outcome rank-one POVM from a Haar
  isometry $\mathbb C^4\to\mathbb C^6$, qutrit $\phi_k$). Their complement is
  entanglement-breaking, so they are degradable.
- "adU": $(\mathrm{AD}_{\gamma_1}\otimes\mathrm{AD}_{\gamma_2})\circ U$ with
  $\gamma_i\sim U[0,1/2]$, degradable since $\mathrm{AD}_\gamma$ is degradable for $\gamma\le1/2$.
- "adph": $(\mathrm{AD}_\gamma\otimes\mathrm{Deph}_p)\circ U$.

Sanity check: for product inputs, the two-use triple equals the sum of one-use triples to
machine precision.

Results are in [`search_two_letter_seed7.log`](search_two_letter_seed7.log): 50 rows, covering
two had4 channels, one had6, one adU and one adph, each at 10 weights. Every gap
$g_2/2-g_1$ lay in $[-6.2\times10^{-9},-1.4\times10^{-11}]$. The two-letter optimizer never
beat the one-letter value, and the optimal two-use triple was the doubled one-use triple. An
earlier pilot run (seed 1, three had4 channels, 5 weights, a scratch driver around the same
`opt_w` that is not included here) gave the same picture, with gaps
in $[-1.4\times10^{-8},-2\times10^{-11}]$. The search only finds local
optima of a nonconvex problem. The randomly drawn channels sit away from capacity thresholds,
where single-user superadditivity usually appears. Absence of evidence here is weak.

**7.** Motivation only. Every mechanism I know of single-letterizes: Claim 4 (one-sided
product), Claim 1 of the codex file (symmetric degradable), and the numerics.

## Verification

- Claims 1–5 were proved by hand in this file. Each uses only the chain rule, strong
  subadditivity, data processing, and the identity
  $I(R_1\rangle BR_2)=I(R_1R_2\rangle B)-I(R_2\rangle B)$. I checked the identity of the
  one-use state in steps 1 and 3: the use-$t$ input is $\rho_{1,t}\otimes\rho_{2,t}$ because
  the block input is a product across senders. No Lean formalization: the problem has
  `lean_status: pending` and no frozen statement.
- **Independent check of Claim 2 in `2026-12-12-codex-new-r1-a.md`.** I rederived its
  converse chain. Twirling enlarges each $F_S$ by separate concavity plus covariance. Per-use
  domination comes from the leaked sector flags. Zero mismatches force deterministic, equal
  flags, so the finite-$n$ first intercept is rational, while the limit is $b/(1+b)$ with
  $b=\log_23$. [`check_intercept.py`](check_intercept.py) compares the closed form
  $\max_s\min\{s,b[1-s-2(\sqrt r-r)/n]\}$ with a direct optimization over the per-slot sector
  laws. They agree to about $10^{-6}$ (grid resolution) for $n=1,\dots,5$:
  0.310600, 0.518295, 0.548669, 0.539670, 0.600585. They approach
  $b/(1+b)=0.613147$ (0.613015 at $n=1000$). New observation: the exact intercept is **not
  monotone** in $n$, since $n=4$ is below $n=3$. The union over $k$ in the YDH formula is
  therefore genuinely a union, not an increasing limit, even for this degradable channel. I found
  no error in codex Claims 1–2. Its Claim 3 still depends on the unverified single-user
  estimate it cites, and I did not recheck that.
- Numerics: the deterministic run `python3 search_two_letter.py 7 4` was stopped after 50
  rows, to stay within the shared-machine budget. Each row takes about 25 s on one core.
  Rerunning with the same seed reproduces the saved log as a prefix.

## Dead ends

- **Product purifications for an entangled sender.** For both senders entangled, Claim 1 needs a
  per-use split of $R_1$ and Claim 3 needs one of $R_2$. Neither exists. Telescoping
  $H(R_1|E^n)$ over uses gives per-use terms of the form $H(XE_t)-H(XA_{1,t})-H(E_t|E_{<t})$.
  At use $t$ the two senders' inputs are not independent given the side system $E_{<t}$, which
  carries information about both of them. This is the quantum version of the conditional
  dependence that time-sharing variables handle in the classical MAC converse. Here there is
  no classical variable to condition on.
- **Separable (classically correlated) inputs via flags.** Write a separable block density as
  $\sum_jp_j\bigotimes_t\sigma_{j,t}$, with a flag $J$ in the reference. Claim 3 then needs a
  *lower* bound on $I(R_2\rangle B^n)$. Dephasing $J$ does give
  $I(R_2\rangle B^n)\ge -H(J|B^n)-\sum_tH(R'_{2,t}|JB_t)$, since a mixed-unitary channel on the
  reference raises $H(R_2B^n)$. But the per-use reference $JR'_{2,t}$ is then a *mixed*
  extension of $\rho_{2,t}$. Coherent information is not monotone under channels on the
  reference, so the per-use terms cannot be compared with $f_1(t)$. The codex symmetry argument
  avoids this only because there the flags are also copied into $E$. Concavity of each $F_S$ in
  each sender's density also points the wrong way, because mixing raises the bounds.
- **Leaked classical helper.** If sender 2's input is dephased and its value leaked to $E$,
  conditioning on the leaked string reduces to Claim 4 with a product helper. But then
  $F_2\equiv0$, so the class is effectively single-user and of no interest.

## References

- Prior attempt: `2026-12-12-codex-new-r1-a.md`. Its Claim 2 was checked here. Claim 4 extends
  its Claim 1 converse to unsymmetric degradable channels when one sender is product.
- J. Yard, P. Hayden, I. Devetak, "Capacity theorems for quantum multiple-access channels:
  classical-quantum and quantum-quantum capacity regions," IEEE Trans. Inf. Theory 54(7), 2008
  (arXiv quant-ph/0501045 v3). Sum-rate additivity and concavity for degradable channels.
- R. A. Chou, "Private classical communication over quantum multiple-access channels,"
  arXiv:2201.11899 (IEEE Trans. Inf. Theory 2022). Single-letter *sum rate* for degradable
  QMACs, both private classical and quantum. Individual rates are not addressed.
- Novelty check: web searches for "degradable quantum multiple access channel quantum capacity
  region single-letter additivity" (and variants) on 2026-12-12 returned YDH, Chou, and the
  simultaneous classical–quantum QMAC paper (quant-ph/0506050). None states the one-sided-product
  domination of the individual bounds, nor a single-letter full region for general degradable
  QMACs. Claims 1–3 are elementary, and some may be folklore. I claim no priority for them
  separately, only for their packaging as Claim 4 and the reduction in Claim 5.
