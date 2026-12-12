---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Earlier attempts reduced the `Statement` at low SNR to a single-scheme test. [EA, Claim 3(b)]
shows that one finite feedback scheme with $V=I(U_1;Y_1^n)+I(U_2;Y_2^n)>E/2$ nats refutes it.
The first-order small-amplitude analysis of [CX]/[GEM] only gives $V\le E/2+o(E)$, so it cannot
decide this test. I push that analysis one order further, in continuous time.

- **Fourth-order formula.** For schemes that are first-order efficient, I derive an explicit
  formula for the $\varepsilon^4$ coefficient $K$ in $V-E/2=\tfrac{\varepsilon^4}{2}K+o(\varepsilon^4)$.
  The optimal second-order "correction" input $\gamma$ is solved in closed form.
- **Cross-check.** I checked the formula against exact quadrature of $V$ for 3-letter nonlinear
  feedback schemes. It matches to 4–5 digits in 12 tests, including the feedback-dependent terms
  and the XOR term.
- **Sign.** Linear and no-feedback schemes give $K\le 0$, as they must. But an explicit 3-phase
  nonlinear scheme gives **$K=+1/12$** with first-order energy 1, so $V/E\approx\tfrac12+\varepsilon^2/24$.

If the expansion's remainder and the continuous-to-discrete step hold, this refutes the
`Statement`. It would also refute the low-SNR conjecture $\kappa=\tfrac12$ of [ER, Claim 9]
and [EA]. These two steps are **not** proved here, so the refutation is a `[heuristic]` claim,
not a disproof.

## Approach

**Notation.**

- [ER] = `2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md`
- [EA] = `2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`
- [CX] = `2026-12-03-codex-attack-gaussian-bc-fb.md`
- [GEM] = `2026-12-05-gemini-4-neon-asymmetric-gap-and-unbounded-low-snr.md`
- [LCF] = `2026-12-08-claude-opus-5-5-lean-closed-form-low-snr.md`

**Why go to fourth order.**

- [EA] shows that the `Statement` implies $V\le E/2$ for **every** finite scheme.
- [CX]/[GEM] show that $V=\tfrac12\sum\|P_1X\|^2+\tfrac12\sum\|P_2X\|^2+O(\sqrt\varepsilon E)$ under the
  zero-input reference measure $Q$, where the projections are orthogonal.
- So small-amplitude schemes meet $E/2$ to first order exactly when the input is
  $x=\alpha(U_1,Y_1)+\beta(U_2,Y_2)$, with each part centred given its own receiver's output.
- Whether $V-E/2$ is then positive or negative is decided by the next nonvanishing order.

**The model.** I work in continuous time, $dY_k=X_t\,dt+dB_k$, which removes the per-letter
penalties of discrete time. By Brownian scaling its efficiency is $\kappa$, as in [ER, §9(ii)].
The scheme family is
$$X_t=\varepsilon\big(\sigma_1 f_t+\sigma_2 g_t\big)+\varepsilon^2\gamma_t,$$
with:

- $\sigma_k$ independent, mean 0, variance 1;
- $f_t=a_t+\int_0^tk(t,u)\,dY_{1,u}$, a function of receiver 1's own past output;
- $g_t=b_t+\int_0^tm(t,u)\,dY_{2,u}$, likewise for receiver 2;
- $\gamma$ arbitrary and adapted.

Every quantity is then a Gaussian-chaos expectation under $Q$.

## Claims

1. **[sketch]** (Exact energy identity.) For any continuous-time feedback scheme,
   $$V-\tfrac E2=\tfrac12\int_0^T\Big(\|X_t\|^2-\mathrm{m}_{1,t}-\mathrm{m}_{2,t}-\mathrm{b}_{1,t}-\mathrm{b}_{2,t}\Big)dt,$$
   where:
   - $\mathrm m_{k,t}=\mathbb E(X_t-\mathbb E[X_t|U_k,Y_k^t])^2$;
   - $\mathrm b_{k,t}=\mathbb E(\mathbb E[X_t|Y_k^t])^2$.

   This is the Kadota–Zakai–Ziv/Duncan formula $I(U_k;Y_k^T)=\tfrac12\int\mathbb E(\mathbb E[X|U_k,Y_k^t]-\mathbb E[X|Y_k^t])^2dt$,
   which holds with feedback from both receivers, rearranged. Standard integrability conditions
   are assumed and not checked.
2. **[heuristic]** (Fourth-order expansion.) For the family above, $V-E/2=\tfrac{\varepsilon^4}{2}\,\mathcal K+o(\varepsilon^4)$.
   - The $\varepsilon^3$ term vanishes identically (Details §2).
   - $\mathcal K=\int J\,dt+\ell(\gamma)-\int\|(I-P_1-P_2)\gamma\|^2dt$.
   - $J$ and the linear functional $\ell$ are explicit Gaussian-chaos expressions (Details §2–3).
   - The derivation is a formal Taylor expansion of the likelihood ratio, $L=1+\varepsilon S+\varepsilon^2(\tfrac12(S^2-\langle S\rangle)+\Gamma)+\dots$.
   - **The remainder is not controlled.**
3. **[sketch]** (Optimal correction.) Given the formula of Claim 2, maximising over $\gamma$ gives
   $$K:=\max_\gamma\mathcal K=\int J\,dt+\int\|\phi_t\|^2dt+\int\|\Psi_s\|^2ds,$$
   where:
   - $\phi_t=f_tF_{1,t}+g_tG_{2,t}$, with $F_1=\int f\,dY_1$ and $G_2=\int g\,dY_2$. This part of
     $\gamma$ is a Schalkwijk–Kailath-type correction, $\gamma_B=-\phi$, that subtracts what the
     receivers can predict.
   - $\Psi_s=\int_s^T\mathbb E[D_s(f_tg_t)\,|\,\mathcal F_s]\,dt$, where $D_s$ is the Malliavin
     derivative. This part is an **XOR**, $\gamma_X=\sigma_1\sigma_2\Psi_s$.
   - All other components of $\gamma$ contribute nothing at this order.
4. **[proved]** (Sanity cases, given Claim 3.)
   - (a) If $f,g$ are deterministic (no feedback in the first-order part), then
     $K=-2(\int a_tb_t\,dt)^2\le0$. This vanishes exactly for time division, the single-user
     Schalkwijk–Kailath situation.
   - (b) If $g$ is deterministic ($m\equiv0$), then
     $K=-\|\int b_t\,I_1(k_t)\,dt\|^2-2(\int ab)^2\le 0$, because the two chain terms cancel.
   - (c) If $b=m=0$ (a single active user), then $K=0$.

   So linear-feedback and one-sided-feedback-in-$f$ schemes never beat $E/2$ at this order. That
   is consistent with $C_{\rm LF}<P/2$ [EA, LCF].
5. **[heuristic]** (Independent numerical cross-check of Claims 2–3.) A piecewise-constant
   continuous-time scheme on three cells, with $\gamma$ chosen in the cells, is exactly a
   3-letter discrete scheme. For such schemes:
   - I computed $V$ **exactly up to quadrature error**: binary messages, conditionally Gaussian
     letter-3 outputs, $48^3$-point Gauss–Hermite quadrature.
   - I extracted $2(V-E/2)/\varepsilon^4$ by Richardson extrapolation from $\varepsilon=0.2$ and $0.1$.
   - In 12 tests this matches the prediction of Claims 2–3, e.g. $-0.202054$ vs. $-0.202024$, and
     $-0.387240$ vs. $-0.387181$ for a test that exercises the XOR pairing term $\ell$.
   - The two tests with $O(1)$-large parameters agree only to $\approx1\%$, as expected from the
     $\varepsilon^6$ remainder.
   - The tests cover the feedback kernels $k,m$, the chain term $T_1$, the noise-feedback
     dictionary (Details §4), and the linear XOR pairing $2\int\mathbb E[h_s\Psi_s]$ at three values
     of the XOR amplitude.
   - **Not independently checked:** the linear pairing of the Schalkwijk–Kailath part $\phi$
     (Claim 3) in a scheme where it is active. That part is classical and is tested only through
     the sanity case Claim 4(a).
6. **[heuristic]** (Positive fourth-order coefficient.) Work on $[0,1]$ with three cells of length
   $\tfrac13$, $r=\sqrt{3/2}$, and the scheme
   $$\text{cell }0:\ X=-\varepsilon\sigma_2,\qquad \text{cell }1:\ X=\varepsilon\sigma_1,\qquad
   \text{cell }2:\ X=\varepsilon r\big(-\sigma_1 W_1+\sigma_2 W_2\big),$$
   plus the optimal $\gamma$ of Claim 3. Here:
   - $W_1$ is receiver 1's **output** increment over cell 0 (when $\sigma_2$ was being sent);
   - $W_2$ is receiver 2's output increment over cell 1 (when $\sigma_1$ was being sent);
   - $\gamma$ is the in-cell Schalkwijk–Kailath correction $-\phi_t$ plus the XOR
     $-\tfrac12\varepsilon^2\sigma_1\sigma_2W_1$ in cell 1.

   This scheme has first-order energy $1$ and $K=1/12$, with $\int J=1/18$ and $\int\|\Psi\|^2=1/36$.
   So $V-E/2\approx\varepsilon^4/24>0$, i.e. $V/E\approx\tfrac12+\varepsilon^2/24$.

   Optimising over all first-chaos kernels on $M$ equal cells gives the following values of
   $\max K/E_1^2$:

   | $M$ | 2 | 3 | 4 | 5 | 6 |
   |---|---|---|---|---|---|
   | $\max K/E_1^2$ | $0$ | $0.08333$ | $0.09629$ | $0.10194$ | $0.10511$ |

7. **[heuristic]** (Consequence, conditional.) Suppose (i) Claim 2's remainder is $o(\varepsilon^4)$ for
   the scheme of Claim 6, and (ii) a fine discrete-time sampling of a continuous-time scheme
   reproduces its $V$ and $E$ in the limit. Then:
   - some finite-length discrete-time scheme for the frozen channel has $V>E/2$;
   - by [EA, Claim 3(b)] and [LCF, Claim 8], $C_{\rm FB,sum}(h,h,P)>C_{\rm LF}(h,h,P)$ for all
     small $h^2P$, i.e. **the `Statement` is false**;
   - also $\kappa>\tfrac12$: nonlinear feedback gives a first-order low-SNR gain, against
     [ER, Claim 9].

   Neither (i) nor (ii) is proved here.

## Details

### 1. Claim 1

The Kadota–Zakai–Ziv/Duncan formula gives
$$I(U_1;Y_1^T)=\tfrac12\int\big(\|\mathbb E[X|U_1Y_1]\|^2-\|\mathbb E[X|Y_1]\|^2\big)\,dt .$$
Since $\|\mathbb E[X|U_1Y_1]\|^2=\|X\|^2-\mathrm m_1$, adding the receiver-2 term and subtracting
$\tfrac12\int\|X\|^2$ gives the identity.

### 2. Claim 2 (outline of the algebra)

**Setting up.** Under $Q$ the outputs are independent Brownian motions $B_1,B_2$, independent
of the messages, and
$$dP/dQ=L=\exp\Big(\int X(dB_1+dB_2)-\int X^2\,dt\Big).$$
Write $S=\int x\,(dB_1+dB_2)$ with $x=\alpha+\beta$, $\alpha=\sigma_1f$, $\beta=\sigma_2 g$, and
$\Gamma=\int\gamma\,(dB_1+dB_2)$.

**First-order terms.** Since $\alpha$ is $(U_1,Y_1)$-measurable and $\beta$ is $(U_2,Y_2)$-measurable,
$$\|X\|^2-\mathrm m_1-\mathrm m_2=\varepsilon^2\Big(2\langle\alpha,\beta\rangle_P+\|\mathbb E_P[\beta|U_1Y_1]\|^2+\|\mathbb E_P[\alpha|U_2Y_2]\|^2\Big)+(\gamma\text{ terms}) .$$
This holds exactly.

**Expanding with Bayes' rule.** Each term is expanded with Bayes,
$\mathbb E_P[\cdot|\mathcal G]=\mathbb E_Q[\cdot L|\mathcal G]/\mathbb E_Q[L|\mathcal G]$.

- At order $\varepsilon^3$ the only term is $\mathbb E_Q[\alpha\beta S]$, and it vanishes because $\mathbb E\sigma_k=0$.
- At order $\varepsilon^4$, per unit time:
$$J+\ell_t(\gamma)-\|\gamma_{\rm res}\|^2,\qquad
J=T_1+\|\mathbb E[\beta S|U_1B_1]\|^2+\|\mathbb E[\alpha S|U_2B_2]\|^2-\|\mathbb E[xS|B_1]\|^2-\|\mathbb E[xS|B_2]\|^2,$$
with
$$T_1=\mathbb E[\alpha\beta(S^2-\langle S\rangle)]=2\int_0^t\mathbb E\big[(A_sg_s+B_sf_s)\psi_{t,s}\big]ds,$$
where:
  - $A=\int f(dB_1+dB_2)$ and $B=\int g(dB_1+dB_2)$;
  - $\psi_{t,s}=\mathbb E[(D^1_s+D^2_s)(f_tg_t)|\mathcal F_s]$, using the Itô product rule and Clark–Ocone duality.

**The linear functional.**
$$\ell(\gamma)=2\int\Big\{\mathbb E[\alpha\beta\Gamma]+\big\langle \mathbb E[\beta S|U_1B_1]+\mathbb E[\alpha S|U_2B_2],\gamma\big\rangle-\langle\mathbb E[xS|B_1],\mathbb E[\gamma|B_1]\rangle-\langle\mathbb E[xS|B_2],\mathbb E[\gamma|B_2]\rangle\Big\}dt .$$
The quadratic part, $-\|\gamma\|^2+\|P_1\gamma\|^2+\|P_2\gamma\|^2=-\|(I-P_1-P_2)\gamma\|^2$, comes from
the same expansion.

### 3. Claim 3

**Decomposition.** Decompose $\gamma$ into its $\sigma$-chaos components $\gamma_0+\sigma_1\gamma_1+\sigma_2\gamma_2+\sigma_1\sigma_2\gamma_{12}$.

- $\ell$ vanishes on the $\sigma_1$ and $\sigma_2$ components.
- On the $B$-only component, $\ell(\gamma_0)=-2\int\langle\phi,\gamma_0\rangle$.
- On the XOR component $\gamma_{12}=h$, Clark–Ocone gives $\ell=2\int\mathbb E[h_s\Psi_s]ds$.
- Both $\phi$ and $\sigma_1\sigma_2h$ lie in the residual space $(I-P_1-P_2)$.

So the supremum is $\int\|\phi\|^2+\int\|\Psi\|^2$, attained at $\gamma=-\phi+\sigma_1\sigma_2\Psi$.
Both parts are adapted.

**Chaos formulas.** For the first-chaos $f,g$, every term reduces to deterministic kernel
integrals. These are listed in `code/fourth-order/k4.py`:

- $F(t,s)=\mathbb E f_tf_s$ and $G(t,s)=\mathbb E g_tg_s$;
- $c_f=\int k(t,s)a_s\,ds$ and $c_g=\int m(t,s)b_s\,ds$;
- the chain kernels $\int k(t,u)k(u,s)\,du$;
- $\Psi_s=\int_s^T\big[k(t,s)\hat g_{t|s}+m(t,s)\hat f_{t|s}\big]dt$.

With these,
$$J=T_1+\|\phi\|^2-2c_fc_g-2\int_0^tG(t,s)\Big[F(t,s)+\int_s^tk(u,s)k(t,u)\,du\Big]ds-(\text{mirror}).$$

### 4. Claim 5: dictionary between continuous cells and letters

**Cells become letters.** With $X$ constant on a cell of length $h$, the cell's output increment
is a sufficient statistic. The cell is then one letter with amplitude $c=\varepsilon\sqrt h\,(\cdot)$,
and feedback of the cell-0 increment enters as $\kappa=\varepsilon h k$.

**Noise versus output.** The discrete test feeds back the receiver's **noise**
$Z_{11}=Y_{11}-X_1$, whereas the expansion uses the **output**. The difference is an automatic
XOR, $\gamma=-\sigma_1\sigma_2(kb_0+ma_1)h$, in cell 2. Its $\Psi$-pairing is zero, so it costs
$h^3(kb_0+ma_1)^2$.

- Without this correction the test $(b_0,k)=(1,1)$ mismatched by exactly $1/27=h^3$.
- With it, all 12 tests agree (`crosscheck_output.txt`, `crosscheck_xor_output.txt`).

### 5. Claim 6

**The value of $K$.** `k4.py` evaluates $K$ with left-point Riemann sums on a grid refined
$R$-fold inside each cell, with Richardson extrapolation in $1/R$ (for $R=40,80$). The two
built-in closed-form checks of Claim 4(a),(b) agree to $10^{-15}$. The scheme above gives
`K = 0.08333333333333347, E1 = 1.0, int J = 0.0555…, Psi^2 = 0.02777…`.

**How the scheme was found.** `search.py` runs L-BFGS on $K/E_1^2$ over all first-chaos data on
$M$ cells. The 3-cell optimum has the 4-parameter support $\{b_0,a_1,k_{20},m_{21}\}$. `probe.py`
shows that dropping any one of $b_0$ or $m_{21}$ kills the gain.

**Mechanism (heuristic).**

- In cell 2 each user's symbol is multiplied by **its own receiver's earlier output**. Each
  receiver knows its own gain exactly, so it sees its signal coherently.
- To the other receiver the signal looks like zero-mean noise. So the cell-2 superposition has
  $\int\mathbb E[f_tg_t]=0$ and incurs no superposition penalty (cf. Claim 4(a)).
- The residual coupling, through what receiver $k$ overheard in the other user's phase, is
  harvested at fourth order by the XOR $\sigma_1\sigma_2\Psi$ and by $T_1$.

## Verification

All scripts are in `attempts/gaussian-bc-feedback-sum-capacity/code/fourth-order/`. Each was run
with `nice -n 10 python3 <script>` (numpy 2.4.4, scipy 1.17.1), and its output is saved next to it.

- **`k4.py`** (formula and closed-form self-tests; output `k4_output.txt`). This checks only
  that the code implements Claims 3–4, not that the derivation is right.
- **`three_letter.py`, `crosscheck.py`, `crosscheck_xor.py`.** These are the independent check
  (Claim 5).
  - The sanity line of `three_letter.py` reproduces the BPSK mutual information to $10^{-16}$.
  - The cross-check outputs are in `crosscheck_output.txt` and `crosscheck_xor_output.txt`.
- **`search.py`** (Claim 6 table; output `search_output.txt`, from `search.py M 3 0` for $M=2..6$).
- **`probe.py`** (exploration of which parameters matter; output not saved).
- **Not verified:**
  - the remainder in Claim 2, and the passage from continuous to discrete time (Claim 7);
  - the linear pairing of the Schalkwijk–Kailath part $\phi$ in an active test;
  - an exact computation of $V$ for any scheme realising $K>0$. Such a scheme needs in-cell
    continuous feedback, so a direct check would need many letters.

## Dead ends

1. **3-letter schemes without in-cell feedback.** Nelder–Mead over the 6-parameter 3-letter
   family of `three_letter.py` (no $\gamma$) gives $\max(V-E/2)/E^2\approx-0.121$ at
   $\varepsilon=0.3$ and $-0.124$ at $\varepsilon=0.15$. This is below 0, at a plain
   time-division point.
   - Obstruction: the per-letter (diagonal) penalty $\approx E_i^2/4$ of each letter has the same
     $\varepsilon^4$ order as the gain.
   - Only the in-cell Schalkwijk–Kailath correction $-\phi$ removes it. That correction needs many
     letters per cell, which puts an exact finite check out of quadrature reach.
2. **Two cells ($M=2$).** $\max K=0$. The gain needs one phase per user before the coupling cell.

## Novelty check

- Prior attempts were read in full: [ER], [EA], `2026-12-02-gemini-audit.md`,
  `2026-12-02-codex-open-network.md`, [CX], [GEM],
  `2026-12-06-claude-opus-5-5-independent-check-asymmetric-gap.md`, and [LCF].
  - All of them conjecture or work toward $\kappa=\tfrac12$.
  - None goes beyond first order in the small-amplitude expansion.
  - None considers symbols modulated by the receiver's own past output.
- No new web search was run this session; [LCF] searched the 2024–2026 literature on
  2026-12-08 and found no converse or nonlinear scheme for this question.
- The ingredients are classical: Duncan/KZZ, Clark–Ocone, and Schalkwijk–Kailath. The
  fourth-order formula and the positive coefficient are, to my knowledge, new. Because they would
  contradict a widely held expectation, they need independent scrutiny before anyone relies on them.

## Follow-up worth doing

1. **Rigorous remainder.** Extend the [CX]/[GEM] likelihood expansion by two orders, under the
   [GEM] exponential-moment hypotheses. The scheme of Claim 6 has Gaussian-chaos amplitudes, so
   those hypotheses hold for small $\varepsilon$.
2. **A discrete-time finite counterexample.** Re-derive the expansion in discrete time, with the
   per-letter penalties included. Then find $R$ letters per cell such that the discrete $K_R>0$,
   and certify $V>E/2$ for one fixed $\varepsilon$ with interval arithmetic. That would give a
   genuine `[proved]` disproof path through [EA] and [LCF].
3. **Problem-file text.** "whether feedback helps at all to first order at low SNR is open
   (conjectured not)". If an independent reviewer confirms this attempt, that conjecture should
   be flagged as doubtful.

## References

- Prior attempts: [ER], [EA], [CX], [GEM], [LCF] (filenames above),
  `2026-12-02-gemini-audit.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-06-claude-opus-5-5-independent-check-asymmetric-gap.md`.
- T. Kadota, M. Zakai, J. Ziv, "Mutual information of the white Gaussian channel with and without
  feedback," IEEE Trans. Inf. Theory 17(4), 1971.
- T. E. Duncan, "On the calculation of mutual information," SIAM J. Appl. Math. 19(1), 1970.
- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006 (Clark–Ocone formula).
- J. P. M. Schalkwijk, T. Kailath, "A coding scheme for additive noise channels with feedback—Part I,"
  IEEE Trans. Inf. Theory 12(2), 1966.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC-BC duality with linear-feedback coding schemes,"
  IEEE Trans. Inf. Theory 61(11), 2015.
