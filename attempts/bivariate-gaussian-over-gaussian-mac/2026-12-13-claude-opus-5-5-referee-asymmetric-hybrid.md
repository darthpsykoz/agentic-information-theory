---
problem: bivariate-gaussian-over-gaussian-mac
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md`. That attempt claims the exact minimum
distortion $D^*=\sigma^2[\sqrt{(1-\rho)N/(N+2P)}+\rho(1-\rho)N/(2(1+\rho)(N+2P))]$ whenever
$(1+\rho)^2(1-\rho)(1+2P/N)\ge4$. It also claims that $D^*(5,1,\tfrac12)=1/\sqrt{22}+1/132$.

I re-derived the converse (codex Claim 1) by hand. I recomputed the scheme from its raw joint
covariance in my own exact-algebra code, which does not reuse the attempt's quartic or its
$m$-parametrisation. All the polynomial identities hold. I proved the strict individual MLK rate
conditions over the **whole** claimed region by a sign-definite factorisation; this is a
stronger certificate than the attempt's own. I also checked MLK Theorem 1 against the published
text.

**Verdict: the main result (Claims 1–3, 5) is CONFIRMED-WITH-REPAIRS.** The repairs are routine:
- power slack via continuity;
- MLK's Gaussian discretisation, which is cited, not proved.

Claim 4 (necessity half) and Claim 6 have unresolved gaps, but the main theorem does not depend
on them. I found no prior work containing the result.

## Approach

1. Read the problem file, AGENTS.md, the template, all three attempts and the attempt's code.
2. Primary sources, with the versions read:
   - Lapidoth–Tinguely, *IEEE T-IT* 56(6):2714–2752, June 2010, the published version (ETH ISI copy, 39 pp.). Pages 2720 and 2724–2725 were rendered as images to read the equations.
   - Minero–Lim–Kim, *IEEE T-IT* 61(4), April 2015, the published version (UCSD copy). Th. 1 and §II-A(c), p. 1511, and the remark on coded time sharing, p. 1512.
   - Lapidoth–Wigger, ISIT 2016 (author copy), Example 1.
   - Tian–Diggavi–Shamai, arXiv:1006.0644, abstract page only.
3. Independent checks, each with a saved `_output.txt`:
   - `code/referee_symbolic_check.py`: exact algebra in $\mathbb Q(r,u)[c,g]/(c^2-c_0^2,\;g^2-\Sigma g+\gamma)$.
   - `code/referee_numeric_check.py`: mpmath at 60 digits, with generic log-det mutual informations.
   - `code/referee_converse_sanity.py`: a scipy multi-start search over *general* asymmetric linear-Gaussian hybrid codes.

Note: the task brief cites LT as "56(11)". The published paper is **56(6), June 2010**, pp. 2714–2752.

## Claims

1. **[proved]** *(Converse; codex Claim 1, re-derived independently.)* $D^*\ge F(t_*)$ holds for
   arbitrary (also nonlinear, locally randomised, unequal-power) block codes under the catalog's
   max-distortion criterion. Verdict: **CONFIRMED.**
2. **[proved]** *(Scheme identities.)* For the scheme of the target's Claim 3, with any $r\in(0,1)$,
   $u>1$ and either labelling of the roots $g_{1,2}$, the following hold exactly in the algebra above:
   - $p_1+p_2=2p$;
   - received power $H=C-rt_*$;
   - $\det\mathrm{Cov}(U\mid Y)=\prod_i\mathrm{Var}(U_i\mid S_i)$, i.e. the MLK sum condition holds with equality;
   - $\mathrm{tr}$ of the posterior error covariance equals $2F(t_*)$.

   In addition, **$D_1=D_2=F(t_*)$ already in each role.** So the role swap is needed only to equalise power ($4.8379/5.1621$ at the test case), not distortion. Verdict: **CONFIRMED.**
3. **[proved]** *(Feasibility on the whole region.)* Write $Q:=-(bu^2-au-ar)$. Then:
   $$\Sigma^2-4\gamma=\tfrac{2(bu+r)(-Q)}{u^2ab(r+u)},\quad q_1+q_2=\tfrac{2(u-1)(-Q)}{u^2ab},\quad q_1q_2=\tfrac{(u-1)(2-bu)Q}{u^2a^2b^2}.$$
   Here $Q<0$ whenever $bu\ge2$. So all three are positive for $bu>2$, and $q_1q_2<0$ just below $bu=2$ (while $Q<0$ still).

   Let $n_i$ be the user-$i$ individual slack multiplied by a positive power of $q_1,q_2$. Then
   $$n_1+n_2=\frac{(u-1)^3(2-bu)^4Q^4}{u^5b^6a^8(r+u)},\qquad n_1n_2=\frac{(u-1)^5(2-bu)^9Q^7}{4u^8b^{12}a^{16}(r+u)^2}.$$
   Both are visibly positive for $bu>2$, since $Q<0$ and $2-bu<0$ there.

   After $r=t/(1+t)$ and $bu=2+w$, which maps the region onto $t,w>0$, every numerator and
   denominator factor of $\Sigma^2-4\gamma$, $q_1+q_2$, $q_1q_2$ and $n_1+n_2$ has **all coefficients
   of one sign**. For $n_1n_2$, exact equality with the displayed closed form is checked. So both individual conditions hold
   strictly on the whole open region $bu>2$, and they degenerate only at $bu=2$, to fourth order.
   Verdict: **CONFIRMED.** This is my own proof route, which differs from the target's (I4).
4. **[proved]** *(Achievability via MLK.)* MLK Th. 1 is stated with exactly the three
   conditions used, including $Q$. The Gaussian adaptation "via the standard discretization method
   [EGK, Secs. 3.4 and 3.8]" is asserted by MLK themselves on p. 1511, for jointly Gaussian
   $(U_1,U_2)$, linear $x_j$ and MMSE decoders, which is precisely this setting. Coded time sharing
   is noted on p. 1512.

   The mixture $Q\in\{\text{role 1},\text{role 2},\text{small-}q\text{ VQ}\}$ makes the averaged sum
   condition strict. Two **repairs** are needed for rigour:
   - (i) Run the scheme at a power $p'<p$ with $b u(p')>2$, and conclude by continuity of $F$ in $p$. The target uses power exactly $p$, but discretised and typicality-based cost constraints need slack.
   - (ii) MLK's distortion is a $\limsup$ and their codes are random. The catalog's "for some $n$" with deterministic encoders follows by the usual averaging and $\varepsilon$-argument.

   The boundary $bu=2$ follows because $D^*$ is convex in $P$ (time and power sharing), hence continuous.
   Verdict: **CONFIRMED-WITH-REPAIRS (routine).**
5. **[proved]** *(Test case.)* $D^*(5,1,\tfrac12)=1/\sqrt{22}+1/132=0.22077647393136801005601349\ldots$
   Here $bu=3.518>2$. My 60-digit evaluation from the raw covariance gives this value to all
   displayed digits. The MLK slacks are $(0.14997,\,0.09115,\,\sim10^{-61})$ nats. Verdict: **CONFIRMED.**
6. **[heuristic]** *(Converse sanity.)* An unrestricted multi-start search over asymmetric
   linear-Gaussian hybrid codes, $c_1\ne c_2$ allowed, never went below $F(t_*)$ (6 parameter points).
   - Where $bu>2$, it rediscovered $F(t_*)$ to $10^{-15}$ without being told the closed form.
   - At $(1,\tfrac12)$, inside the open band, the best found is $F+5.85\cdot10^{-6}$, matching the target's Claim 8.
7. *(Target Claims 4 and 6.)* Two gaps remain here. Verdict: **UNRESOLVED-GAP**, which does not affect Claims 1–3.
   - The identity $H+rJ=a(1+p_1+p_2)-\tfrac{ar}{2}(c_1-c_2)^2$ is correct; I verified it by hand.
   - The *necessity* statements are not proved in the target: "reaching $F$ forces equal analog gains" and "within the scalar family $F$ is not attained when $bu<2$". They need a single-letter version of the converse for the hybrid-coded posterior given $(U,Y)$, in particular a single-letter bound $b/d_B\le J$, and the target does not supply one.
   - Claim 6 is correctly labelled [sketch]. My numerical search supports both claims at $(1,\tfrac12)$.
8. *(Target Claim 7, audit of gemini.)* Verdict: **CONFIRMED** for the parts I checked. I did not recheck gemini's double-precision remarks.
   - LT eq. (24), p. 2720, reads exactly $P_2(1-\rho^2)^2(P_1+2\rho\sqrt{P_1P_2})\le N\rho^2(2P_2(1-\rho^2)+N)$, so gemini Claim 3(b) misquotes it.
   - Gemini Dead end 1 ("asymmetric MLK + role swap … strictly worsen") is refuted by Claims 2–5 above.

## Details

**Converse.**
- **Mean removal.** Remove the input means; the receiver can re-add them, so the MMSEs are unchanged.
- **Wyner representation.** Write $S_i=\sqrt r W+\sqrt b E_i$. Then $X_1,X_2$ are conditionally independent given $W$, local randomness included. Hence $\|E[L|W]\|^2-4c_{12}=\|E[X_1|W]-E[X_2|W]\|^2\ge0$ for either sign of $c_{12}$.
- **Contraction to $A$.** $(B,\text{local})\perp(A,W)$, so $E[L|A,W]=E[L|A]$ and $E[L|W]=E[E[L|A]|W]$. Witsenhausen's tensorised maximal correlation gives $\rho_m(A,W)^2=\mathrm{corr}^2=2r/a$, so $\|E[L|W]\|^2\le\frac{2r}{a}\|E[L|A]\|^2$.
- **Power budget.** Then $J=1+\|L\|^2-\|E[L|A]\|^2\le1+P_1+P_2-2c_{12}/r$ and $H=1+P_1+P_2+2c_{12}$, so $H+rJ\le a(1+P_1+P_2)\le C$.
- **Entropy bounds.** Gaussian maximum entropy, $\det\le\prod\mathrm{diag}$ and Jensen give $ab/(d_Ad_B)\le H$. With $I(B;Y)\le I(B;Y|A)$ (since $A\perp B$) and $h(Y|A)\le h(Y-E[Y|A])$, they also give $b/d_B\le J$.
- **Optimisation.** With $t=b/d_B\in[1,J]$ we get $d_A\ge at/(C-rt)$. Since $\max_iD_i\ge(D_1+D_2)/2\ge(d_A+d_B)/2\ge F(t)$, we have $D\ge F(t_*)$. $F$ is strictly convex on $[1,C/r)$, $t_*=C/(r+u)$, and $F(t_*)=a/u+br/(2C)=\sqrt{ab/C}+br/(2C)$, which is the claimed closed form.
- **Weaker bounds.** At the test case LT Cor. IV.1 gives $0.21651<F$. LW ISIT 2016 states that its Gaussian bound is weaker than LT's.

**Achievability algebra.** Set $\tilde U_i=U_i/\sqrt{q_i}=S_i+N_i$, where $\mathrm{Var}N_i=1/q_i$. Then
$X_i=cS_i+(c-g_i)N_i$. Congruence-scaling $\mathrm{Cov}(\tilde U_1,\tilde U_2,Y)$ by
$\mathrm{diag}(q_1,q_2,q_1q_2)$ gives polynomial entries. Each MLK slack equals a positive monomial
in $q_1,q_2$ times a polynomial:
- the user-1 slack, $\det K_{U_2Y}-q_1\det K=(q_1\det K'_{23}-\det K')/(q_1^3q_2^4)$;
- the sum slack, analogously.

All identities are checked as exact zero elements of the 4-dimensional algebra over
$\mathbb Q(r,u)$, with basis $1,c,g,cg$. They therefore hold for both root labellings. The output
lists the closed forms.

**MLK conditions in Gaussian form.** Under $U_1-S_1-S_2-U_2$:
- the user-1 condition is $I(U_1;S_1|U_2)<I(U_1;Y|U_2)$, which is equivalent to $\mathrm{Var}(U_1|U_2,Y)<\mathrm{Var}(U_1|S_1)$;
- the sum condition is equivalent to $\det\mathrm{Cov}(U|Y)<\det\mathrm{Cov}(U|S)$.

My numeric script does not use these reductions. It evaluates all six mutual informations from
log-determinants.

## Verification

- `code/referee_symbolic_check.py`: exact identities (1)–(4) are all `True`, and the factorised sign reports are in the saved output. Runtime is a few minutes.
- `code/referee_numeric_check.py`: test case and 512 points ($r\in(0,1)$, $bu/2\in(1+10^{-8},10^4)$, 39×8 grid plus 200 random points).
  - $\max|D-F|/F=2\cdot10^{-51}$;
  - $\max|\bar p-p|/p=4\cdot10^{-61}$;
  - minimum individual slack $1.3\cdot10^{-17}>0$, attained at $bu/2=1+10^{-8}$, consistent with fourth-order degeneration;
  - below the boundary ($bu=1.98$), $q_1<0$, as claimed.
- `code/referee_converse_sanity.py`: see Claim 6. This is floating point only and proves nothing.
- Not done: no Lean (none requested; `lean_status: pending`). I did not re-prove MLK's discretisation lemma. I did not check gemini Claims 4–6 or the target's Claim 8.

## Novelty and paper-worthiness

**Searches.**
- LT 2010 does not state the problem as a named open question. The gap is implicit in Fig. 7 and §IV.
- LT's summary asserts that the symmetric superposition scheme is "optimal or close to optimal at all SNRs". The present result shows the symmetric version is strictly suboptimal at $(5,\tfrac12)$, a gap of $1.34\cdot10^{-5}$. The asymmetric case of LT's *own* Th. IV.6 family attains $D^*$ there. The asymmetric scheme is an exact MLK instance; whether LT's Gaussian-specific rate conditions (45) also admit it was **not** checked.
- Web searches (2010–2026) on exact distortion, hybrid optimality and outer bounds for this problem returned LT, Lapidoth–Wigger 2016, Lapidoth–Saeedi Bidokhti–Wigger 2017, Bross–Laufer (conferencing), Jiang et al. (minimum energy), zero-delay schemes and Yu–Li–Chen (common part). None gives an exact $D^*$ above LT's threshold. I could not read Setayesh–Behroozi–Khalaj (2017); it is an outer-bound letter and cannot conflict with the achievability.
- I believe the tightness result is new. The converse's novelty rests on codex's search, which my reading of LW 2016 supports.

**Paper-worthiness.** The codex converse together with this scheme settles $D^*$ exactly for
$P/N\ge 2/((1+\rho)^2(1-\rho))-\tfrac12$. This covers the 2010 test case and the whole high-SNR
regime, and it refines LT's high-SNR asymptotics to an exact formula. Against the *IEEE T-IT* bar:
- **Novelty:** 4–5.
- **Significance:** 4. It closes most of a well-known gap, but the band $(p_{\rm codex},\,2/(a^2b)-\tfrac12)$ remains open, e.g. $(0.812,1.278)$ at $\rho=\tfrac12$.
- **Correctness:** 5 after the routine repairs.

This is a credible Full Paper, conditional on the following.
- The Lean gate in AGENTS.md: the converse and the algebraic identities would need formalisation. MLK achievability would have to be stated as an assumed external theorem or labelled as cited.
- A self-contained Gaussian achievability appendix, or a precise invocation of MLK plus the discretisation lemma.
- Removing or proving the necessity statements in target Claim 4.

**Strongest case for rejection.** The achievability rests on a cited, not reproved, extension of a
discrete-alphabet theorem to Gaussian sources with power constraints. The sum-rate condition is
used *at equality*, and strictness is recovered only by a time-sharing perturbation. A referee could
demand a direct Gaussian proof. The fix is standard (MLK assert it for exactly this example), so I
judge this a presentation issue rather than a gap.

## Dead ends

- My first symbolic implementation used generic rational-function determinants with $1/q_i$ entries. It did not finish in about 5 minutes and was abandoned, so do not reuse that approach. The quadratic-tower algebra with congruence scaling finishes in minutes.
- Fully factoring $n_1n_2$ after the $(t,w)$ substitution did not finish in 25 minutes and was abandoned. The script now checks exact equality of $n_1n_2$ with the stated closed form instead. Its sign is then elementary: $Q<0$ because $bu^2-au-ar$ equals $2-r-r^2>0$ at $u=2/b$ and increases for $u>a/(2b)$.

## References

- Target: `attempts/bivariate-gaussian-over-gaussian-mac/2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md`. Converse source: `…/2026-12-12-codex-new-r1-c.md`. Audited: `…/2026-12-12-gemini.md`.
- A. Lapidoth, S. Tinguely, "Sending a bivariate Gaussian over a Gaussian MAC," *IEEE Trans. Inf. Theory*, vol. 56, no. 6, pp. 2714–2752, Jun. 2010. Read: Th. IV.1, IV.3/eq. (24), IV.6/eqs. (40)–(50), Cor. IV.7, §V.
- P. Minero, S. H. Lim, Y.-H. Kim, "A unified approach to hybrid coding," *IEEE Trans. Inf. Theory*, vol. 61, no. 4, Apr. 2015. Read: Th. 1, §II(c), §II-A, pp. 1511–1512.
- A. Lapidoth, M. Wigger, "A necessary condition for the transmissibility of correlated sources over a MAC," ISIT 2016. Read: Example 1.
- C. Tian, S. Diggavi, S. Shamai, "The achievable distortion region of bivariate Gaussian source on Gaussian broadcast channel," arXiv:1006.0644. Read: abstract only. It claims a complete matched-bandwidth characterisation, which supports the target's catalog note.
- H. S. Witsenhausen, "On sequences of pairs of dependent random variables," *SIAM J. Appl. Math.*, 1975, for the tensorisation of maximal correlation. Cited from standard knowledge; not re-read.
