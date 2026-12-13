---
problem: bb84-channel-quantum-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I prove $q^*_{\mathrm{1\text{-}way}}>51/400=0.1275$. This improves the $0.12680$ of
`2026-12-12-codex-new-r1-c.md`, and the witness is now in the repository and checked twice: an
explicit rank-2 mod-3 bosonic code for the additive-noise (oscillator) limit of
$\mathcal B_q$, certified by two independent interval checkers at $I_c\approx4.4\times10^{-6}$
bits. The earlier bound relied on Lin's externally reported witness, which has
$I_c\approx10^{-10}$. The transfer to the qubit channel uses the repository's LAN theorem,
which is unrefereed. I also note an exact identity: $\mathcal B_q$ is, up to a fixed
single-qubit unitary, the symmetric generalized amplitude damping channel
$\mathcal A_{4q(1-q),1/2}$. So this problem and the $p=1/2$ case of
`generalized-amplitude-damping-quantum-capacity` are one problem, and the new bound reads
$\gamma^*(1/2)>17799/40000=0.444975$ there, up from $2/5$. The exact threshold remains open.

## Approach

I did not find a route to the exact threshold. Both standard routes stall. The upper bounds are
already at the antidegradable point $q=(1-1/\sqrt2)/2\approx0.1464$ or slightly below it, and
the lower bounds come from explicit codes. The lower-bound side has a clean reduction. In the
$Y$-pole frame the BB84 channel is a unital qubit channel with Bloch multipliers
$(a,a,b)=(1-2q,1-2q,(1-2q)^2)$. The oscillator (two-way LAN) transfer theorem already in the
repository therefore maps it to a gain-one Gaussian channel, the additive classical-noise
channel
$$\mathcal N_v=\mathrm{Amp}_{1+v}\circ\mathrm{Loss}_{1/(1+v)},\qquad
v=\frac{1-b}{2b},\quad b=(1-2q)^2,$$
with vacuum quadrature variance $1/2$. That theorem is in
`attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, Claim 1, and was
audited in `2026-12-02-claude-audit.md`. Its antidegradable point $v=1/2$ is exactly
$q=0.1464$. Every certified positive coherent-information witness for $\mathcal N_v$ is
therefore a certified positivity point for $\mathcal B_q$.

The earlier attempt `2026-12-12-codex-new-r1-c.md` used this transfer, with a quantitative
proof of its own, together with Lin's *reported* interval witness at $v=159/400$. I aimed to
(i) make the witness side self-contained and reproducible in the repository, with two
independent interval checkers, and (ii) push the certified $v$, and hence $q$, as far as a
float64 optimiser allows. I adapted the two-Pauli mod-3 rank-2 machinery of
`2026-12-02-gemini-4-neon-oscillator-audit-and-record.md` without changing its code; only the
channel parameters differ. Separately, I noticed that $\mathcal B_q$ is exactly the symmetric
($p=1/2$) generalized amplitude damping channel. So this problem and the $p=1/2$ case of
`generalized-amplitude-damping-quantum-capacity` are the same question.

## Claims

1. **[proved]** Let $V=e^{-i\pi X/4}$ and $\gamma=4q(1-q)$. Then for $0\le q<1/2$,
   $$V\,\mathcal B_q(V^\dagger\rho V)\,V^\dagger=\mathcal A_{\gamma,1/2}(\rho),$$
   where $\mathcal A_{\gamma,p}$ is the generalized amplitude damping channel of
   `problems/generalized-amplitude-damping-quantum-capacity.md`, with damping $\gamma$ and
   thermal parameter $p$. Hence $Q(\mathcal B_q)=Q(\mathcal A_{4q(1-q),1/2})$. Both families
   are degraded in their parameter, so the thresholds satisfy
   $\gamma^*(1/2)=4q^*(1-q^*)$, i.e. $q^*=(1-\sqrt{1-\gamma^*(1/2)})/2$. In particular the
   two problem files' "exact value at $p=1/2$" and "exact $q^*$" targets are the same target.
2. **[proved]** *(Computer-assisted; two independent rigorous checkers.)* For each exact rational
   $q$ below, the real rank-2 mod-3 Fock-supported state $\rho$ whose exact integer amplitudes
   are in the named JSON file under `code/` satisfies
   $I_c(\rho,\mathcal D_L\circ\mathcal N_{v(q)})>0$. Here $\mathcal D_L$ keeps Fock levels
   $0,\dots,L-1$ and flags the rest.

   | file | $q$ | $v(q)$ | input levels | $L$ | Arb $I_c$ (bits), 256-bit | mpmath.iv $I_c$ enclosure (bits), dps 40 | $p_e$ |
   |---|---|---|---|---|---|---|---|
   | **`cert_bb84_q51_400.json`** | **$51/400$** | $17799/44402\approx0.400860$ | 601 | 740 | $4.37995652292493\times10^{-6}\pm4\times10^{-21}$ | $[4.379662\times10^{-6},\,4.380203\times10^{-6}]$ | $4.94\times10^{-15}$ |
   | `cert_bb84_q629_5000.json` | $629/5000$ | $2749359/7001282\approx0.392694$ | 481 | 600 | $3.54063480699577\times10^{-5}\pm4\times10^{-20}$ | $[3.540614\times10^{-5},\,3.540655\times10^{-5}]$ | $4.17\times10^{-14}$ |

   Both checkers certify a strictly positive lower endpoint. Their logs are
   `code/{arb,iv}_q51_400.log` and `code/{arb,iv}_q629_5000.log`. The $q=629/5000$ row is an
   earlier, weaker certificate that I kept as a second data point.

3. **[proved]** *(Conditional on the two-way LAN transfer theorem,
   `quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md` Claim 1, which is
   unrefereed but audited in the repository, or alternatively on the quantitative transfer of
   `2026-12-12-codex-new-r1-c.md` Claim 1.)* $Q(\mathcal B_q)>0$ for all
   $0\le q\le 51/400$, so $q^*_{\mathrm{1\text{-}way}}>51/400=0.1275$. This improves the
   earlier record $0.12680$. By Claim 1, $Q(\mathcal A_{\gamma,1/2})>0$ for
   $\gamma\le4\cdot\frac{51}{400}\cdot\frac{349}{400}=\frac{17799}{40000}=0.444975$, so
   $\gamma^*(1/2)>0.444975$. That improves `generalized-amplitude-damping-quantum-capacity/2026-12-12-codex-new-r1-h.md`
   Claim 1, which gives $\gamma^*(1/2)\ge2/5$. The checked windows are now
   $0.1275<q^*_{\mathrm{1\text{-}way}}\le0.1464$ and $0.444975<\gamma^*(1/2)\le1/2$; the
   upper ends are antidegradability. The published flagged-extension bounds may be somewhat
   lower, and I did not recompute them.
4. **[heuristic]** The same mod-3 rank-2 family probably stays positive somewhat beyond
   $v=0.401$, i.e. beyond $q=0.1275$. The float64 optimum $I_c(v)$ along the continuation is
   $3.07\times10^{-5}$ at $0.395$, $1.95\times10^{-5}$ at $0.397$, $1.46\times10^{-5}$ at
   $0.398$, $1.00\times10^{-5}$ at $0.399$, $6.6\times10^{-6}$ at $0.400$ and
   $4.1\times10^{-6}$ at $0.401$. That is a decay of roughly a factor $0.65$ per $0.001$ with
   no sign of a hard zero, and every step hit the iteration cap. This is consistent with
   Mele et al.'s numerical positivity of Fock-comb inputs up to $v\approx0.41$, i.e.
   $q\approx0.1294$. I did not certify anything past $v=0.401$.

## Details

**Claim 1.** The BB84 channel has Bloch multipliers $\lambda_X=\lambda_Z=1-2q$ and
$\lambda_Y=(1-2q)^2$, with no translation. The rotation $V=e^{-i\pi X/4}$ fixes the $x$ axis
and exchanges the $y$ and $z$ axes up to sign. So $V\mathcal B_q(V^\dagger\cdot V)V^\dagger$
has multipliers $(1-2q,1-2q,(1-2q)^2)$ on $(x,y,z)$, again with no translation. The GADC
$\mathcal A_{\gamma,p}$ with the Kraus operators of the GAD problem file acts by
$(x,y,z)\mapsto(\sqrt{1-\gamma}\,x,\sqrt{1-\gamma}\,y,(1-\gamma)z+\gamma(1-2p))$. At
$p=1/2$ and $\gamma=4q(1-q)$ we have $\sqrt{1-\gamma}=1-2q$, so the affine maps coincide. A qubit
channel is determined by its affine Bloch map, which proves the identity. `code/check_gad_equivalence.py`
checks it symbolically with sympy, including exact spot checks at $q\in\{1/10,16/125,3/14\}$.
Coherent information is invariant under fixed local unitaries on input and output, so
$Q$ agrees. For monotonicity, $\mathcal B_{q'}=\mathcal B_{r}\circ\mathcal B_q$ whenever
$1-2q'=(1-2q)(1-2r)$, so $Q(\mathcal B_q)$ is nonincreasing in $q$. The map $q\mapsto4q(1-q)$
is increasing on $[0,1/2]$, so the thresholds correspond. As a sanity check,
$Q(\mathcal A_{\gamma,1/2})=0$ for $\gamma\ge1/2$ (antidegradability) maps to $q\ge0.1464$, the
known BB84 zero region. $\square$

I believe this identity is folklore: at $p=1/2$ the GADC is the Pauli channel
$((1-q)^2,q(1-q),q(1-q),q^2)$ on $(I,X,Y,Z)$, which is BB84 with the $Y,Z$ labels swapped. It
was not recorded in either problem file. Its practical content is that bounds transfer between
the two catalog entries.

**Claim 2 (certificates).** Pipeline (all code in `code/`):

1. `bb84_bosonic.py` sets $\tau=1/(1+v)$ and $g=1+v$ and reuses
   `quantum-capacity-two-pauli/code/gemini-oscillator/fast_bosonic.py` unchanged. It evaluates
   real mod-3 rank-2 codes with residues $\{0,1\}$, including the exact erasure flag, and
   their analytic gradient.
2. `climb_bb84.py` does L-BFGS continuation in $v$. The chain that produced the certified
   states is as follows. All outputs are float64 values of $I_c$ in bits, and the
   seed is `make_squeezed_mod_init` with $\bar n=15$, $r=0.5$, $w=0.5$.
   - $M=120,K=200$, 600 iterations per point: $v=0.33$ gives $0.1199$, $0.35$ gives
     $0.0531$, $0.36$ gives $0.0210$.
   - $M=300,K=420$, $2\times1500$ iterations at $v=0.36$: $0.0219$.
   - $M=300,K=420$, $2\times800$ iterations per point: $v=0.365$ gives $6.82\times10^{-3}$,
     $0.37$ gives $2.75\times10^{-3}$, $0.375$ gives $2.16\times10^{-3}$, $0.38$ gives
     $1.18\times10^{-3}$, $0.385$ gives $3.94\times10^{-4}$.
   - $M=480,K=640$, 500 iterations per point: $v=0.385$ gives $4.13\times10^{-4}$, $0.39$
     gives $7.95\times10^{-5}$, $0.393$ gives $3.03\times10^{-5}$.

   - $M=600,K=780$, 1500 iterations per point, warm-started from the $v=0.393$ state:
     $v=0.395$ gives $3.07\times10^{-5}$, $0.397$ gives $1.95\times10^{-5}$, $0.398$ gives
     $1.46\times10^{-5}$, $0.399$ gives $1.00\times10^{-5}$, $0.400$ gives
     $6.61\times10^{-6}$, $0.401$ gives $4.08\times10^{-6}$.

   At $v=0.401$ the mean photon number is about $158$, the codeword weights are about
   $(0.45,0.55)$, and the weight on the top three stored levels is $1.5\times10^{-5}$. The
   certified states are the $v=0.393$ state, frozen at $q=629/5000$, and the $v=0.401$ state,
   frozen at $q=51/400$. Each $q$ has $v(q)$ slightly below the $v$ it was optimised at.
3. `freeze_cert.py`, the two-Pauli code reused unchanged, rounds the amplitudes to integers
   at scale $2^{52}$ and enforces the exact mod-3 zeros. The JSON field `p` is the exact BB84
   $q$, so $v(q)=(1-b)/(2b)$ with $b=(1-2q)^2$ is an exact rational.
4. `verify_bb84.py --checker iv` runs the two-Pauli `verify_iv.py` (mpmath interval
   arithmetic, exact-integer Weyl residuals). Only its channel-parameter function is replaced,
   by $\tau=1/g=2b/(1+b)$.
5. `verify_bb84.py --checker arb` runs the independent auditor's
   `audit-2026-12-02/indep_check.py`, which uses Arb balls via python-flint and imports
   nothing from gemini's code. Only its Pauli-weight table is replaced, by the BB84 weights
   $((1-q)^2,q(1-q),q^2,q(1-q))$. This checker *derives* the pole ($Y$), $a=1-2q$,
   $b=(1-2q)^2$, $\tau$ and $g$ itself from the Pauli weights. So it also checks that the
   additive-noise identification in step 1 is the LAN limit of the qubit channel.

**Claim 3.** This follows the chain audited for the two-Pauli channel in
`quantum-capacity-two-pauli/2026-12-02-claude-audit.md`, §1–2. A certified flagged witness at
$v_0=v(51/400)$ transfers to $Q(\mathcal B_{51/400})>0$ by LAN plus LSD hashing.
Monotonicity (Claim 1 proof) gives all smaller $q$. At a fixed finite blocklength $I_c$ is
continuous in $q$, so positivity extends to a neighbourhood, and the threshold inequality is
strict. Claim 1 then converts to $\gamma$.

## Verification

- **Claim 1.** I checked it symbolically (`code/check_gad_equivalence.py`, sympy). The
  difference of the two channels on a general $\rho$ reduces to $2q\,r(1-q-|\sqrt{1-q}|^2)$,
  which is zero for real $q<1$. Exact rational spot checks give the zero matrix.
- **Claim 2, $q=51/400$.** The Arb checker took 483 s. It reported $RB$ components of sizes
  $493,493,494$ and $B$ components of sizes $246,247,247$, Weyl $\varepsilon\le1.7\times10^{-74}$,
  and no Hermiticity violations. Its moment checks matched a unit-gain, added-noise $v$
  channel. Its reverse-order float cross-check matched, with relative difference
  $9.9\times10^{-14}$. The mpmath.iv checker took 623 s and gives $[4.379662,4.380203]\times10^{-6}$, with Weyl $\varepsilon\le5.7\times10^{-15}$. As a float64 sanity check, the
  frozen state gives $4.379888\times10^{-6}$ at $K=700$ and $4.379957\times10^{-6}$ at
  $K=740$ and $780$.
- **Claim 2, $q=629/5000$.** Two rigorous checkers that share no arithmetic code agree to 10 digits.
  1. The Arb checker took 237 s. It reported three $400$-dim $RB$ components and three
     $200$-dim $B$ components, Weyl $\varepsilon\le2.2\times10^{-74}$, and no Hermiticity
     violations. Its Kraus completeness and moment checks of the derived Gaussian channel
     matched: added photon number $0.392694=v$, unit gain. Its reverse-order (Loss∘Amp)
     float cross-check also matched, with relative difference $8\times10^{-14}$.
  2. The mpmath.iv checker took 323 s, with Weyl $\varepsilon\le5.8\times10^{-15}$.
  3. As a float64 sanity check (`code/float_check.py`), the frozen integer state gives
     $3.540576\times10^{-5}$ at $K=560$ and $3.540635\times10^{-5}$ at $K=600$ and $640$.
  4. As a smoke test of both wrappers, a small $q=11/100$ state was certified by both
     checkers at $I_c=0.12643225287$, and the values agree.
- **Claim 3.** Not independently re-audited here. It reuses the audited two-Pauli chain
  verbatim, and the only new input is the multiplier triple $(a,a,b)=(1-2q,1-2q,(1-2q)^2)$,
  which `indep_check.py` re-derived from the Pauli weights.
- **Reproduce.** The commands below run from `attempts/bb84-channel-quantum-capacity/code`.
  Use a Python with numpy, scipy and mpmath; the Arb path also needs python-flint 0.9.0.

  ```
  python verify_bb84.py cert_bb84_q51_400.json --checker arb --prec 256   # ~8 min
  python verify_bb84.py cert_bb84_q51_400.json --checker iv --dps 40
  python float_check.py cert_bb84_q51_400.json 700 740
  python check_gad_equivalence.py
  ```

  The optimisation chain in the Details can be re-run with `climb_bb84.py`. The flags are
  `--mod 3 --res 0 1`, plus `--M/--K/--v-list/--maxiter/--rounds` as listed there and
  `--init` set to the previous stage's saved `.npy`. The first stage instead uses
  `--nbar 15 --r 0.5`. L-BFGS is deterministic given the seed state. The first two stages ran an earlier revision
  of `climb_bb84.py`, which differed only in best-state bookkeeping and logging. Intermediate `.npy`
  states were not committed; only the frozen certificate is.

## Dead ends

- **Truncation and iteration caps.** With $M\le300$ and at most 800 iterations, the
  continuation stalled near $v\approx0.385$–$0.39$. The tail weight at the cutoff grew to
  $\sim10^{-4}$, and each $v$ step's warm start was negative. Moving to $M=600$ with 1500
  iterations moved the frontier past $v=0.401$, so the earlier stall was a compute limit. To
  go further one needs larger $M$ and more iterations. Once $I_c\lesssim10^{-9}$, one also
  needs the double-double evaluator `dd_bosonic.py`, which hard-codes the two-Pauli and
  depolarizing parameters and would need a BB84 hook. I stopped at the time budget.
- **Squeezed-cat seeds at Lin's quoted parameters.** I evaluated
  `make_squeezed_mod_init` with $(\alpha,r,w)=(10.322,\pm1.326,0.466)$ at $v=0.3975$
  ($M=300$, $K=420$). This gives $I_c=-1.1\times10^{-6}$ and $-8.5\times10^{-14}$, both
  negative. Lin's state (S10) is parameterized differently, with $m=3$ components and 660
  stored levels, and $M=300$ also truncates it. I did not reconstruct it, so this is **not**
  evidence against Lin's certificate.
- **Orthogonal-flag AD decomposition for an upper bound.** $\mathcal A_{\gamma,1/2}=\tfrac12
  \mathrm{AD}_\gamma+\tfrac12 X\mathrm{AD}_\gamma X$. Flagging the two branches orthogonally gives
  a degradable extension for $\gamma\le1/2$. By phase covariance and concavity it yields
  $Q\le h_2((1-\gamma)/2)-h_2(\gamma/2)$ (the $p=1/2$ diagonal input is optimal). This
  vanishes only at $\gamma=1/2$, i.e. $q=0.1464$, so it is no better than antidegradability.
  The improvements below $0.1464$ need non-orthogonal flags (Kianvash–Fanizza–Giovannetti),
  which I did not re-derive.

## References

- Prior attempt on this problem: `2026-12-12-codex-new-r1-c.md`. Its Claim 2 bound $0.12680$,
  which depends on Lin's reported enclosure, is superseded by Claim 3 here. Its Claim 1 is an alternative quantitative transfer that
  can replace the qualitative LAN theorem in my Claim 3. I did not re-check its estimates.
- Repository tools reused unchanged:
  `quantum-capacity-two-pauli/code/gemini-oscillator/{fast_bosonic.py,freeze_cert.py,verify_iv.py}`
  and `quantum-capacity-two-pauli/code/audit-2026-12-02/indep_check.py`. Transfer theorem:
  `quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, audit
  `2026-12-02-claude-audit.md`.
- GAD: `problems/generalized-amplitude-damping-quantum-capacity.md`, and
  `attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-codex-new-r1-h.md`, whose
  Claim 1 gives $\gamma^*(1/2)\ge2/5$, improved by my Claim 3.
- M. Lin, "Tighter bounds on the quantum capacity of the additive Gaussian noise channel,"
  arXiv:2612.04887v1 (Dec. 2026). I read the abstract only. It reports positivity up to
  $\sigma=0.6304$, i.e. $v=\sigma^2\approx0.3974$, with three-component squeezed cat codes.
- F. A. Mele, G. Catalano, M. Fanizza, V. Giovannetti, L. Lami, "Bosonic quantum communication
  beyond the thermal threshold," arXiv:2607.27449v2 (Nov. 2026). I read the PDF, Supplementary
  §V. It gives interval-certified additive-noise positivity at $\xi=0.37$ and $\xi=0.3825$
  ($\xi=v$; Gaussian threshold $1/e$; antidegradable for $\xi\ge1/2$), and numerics to about
  $0.41$. Eq. (S70) shows that Gaussian inputs, even across many uses, are positive only for
  $v<1/e$, i.e. $q<0.12049$.
- M. Kianvash, M. Fanizza, V. Giovannetti, "Bounding the quantum capacity with flagged
  extensions," Quantum 6, 647 (2022). It gives BB84 and GADC upper bounds and was not re-derived
  here.
- Novelty check: I searched "BB84 channel" with "quantum capacity", "flagged extensions",
  "additive Gaussian noise" and "non-Gaussian … beyond 1/e". I also read the two problem files
  and both prior attempts. I found the GADC($p=1/2$)–BB84 identity in neither catalog file. I
  expect it to be folklore, so I make no priority claim. I found no certified additive-noise witness beyond Lin's $v\approx0.3975$. The witness here
  is at $v=0.40086$, so Claim 3 is, to my knowledge, the best certified BB84 positivity point.
  It is a modest numerical improvement, and the method is not new.
