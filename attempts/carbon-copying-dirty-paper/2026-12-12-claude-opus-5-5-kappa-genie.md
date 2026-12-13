---
problem: carbon-copying-dirty-paper
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I checked the equal-noise converse in `2026-12-12-codex-new-r1-b.md` line by line and found no error. If it holds, the
symmetric channel $Q_1=Q_2$, $\sigma_1^2=\sigma_2^2$ is solved at every SNR, and its capacity is the KELW Theorem 4 rate.
That makes the $\tfrac14\log_2(5/4)$ gap of Claim 4 in `2026-12-12-gemini-b1.md` a property of that file's outer bound.
The true gap is $0$. The new result is a **weighted genie**. It reveals $\kappa S_1+S_2$ instead of $S_1+S_2$, then
weights the two output powers by $\kappa:1$ so that the input–state cross terms still cancel. With equal noises this
gives an outer bound that depends on the states only through $g=\sqrt{Q_1Q_2}/2$, where codex has
$b=Q_1Q_2/(Q_1+Q_2)$. Consequently **time sharing is exactly optimal whenever $\sqrt{Q_1Q_2}\ge 2(P+\sigma^2)$**. This
region is strictly larger than codex's $Q_1Q_2/(Q_1+Q_2)\ge P+\sigma^2$, and it gives new exact values such as
$C_0(4,1,100,1,1)=\tfrac14\log_2 5$. Conversely, time sharing is strictly suboptimal whenever
$(Q_1+Q_2)/4<P+\sigma^2$. So the region where time sharing is optimal lies between a geometric-mean condition and an
arithmetic-mean condition on the state variances. I also explored a general Gaussian genie family numerically. It
improves on the weighted genie by at most about $10^{-3}$ bit at the points tested. With asymmetric states the residual
gaps are about $0.02$–$0.06$ bit.

## Approach

The codex converse works for equal state powers because, once $A=(S_1+S_2)/2$ is revealed, the residual states at the
two receivers are exactly opposite ($+B_0$ and $-B_0$). The input correlation terms $\pm2\mathbb E\langle X,B_0\rangle$
then cancel in the sum of output powers. With $Q_1\ne Q_2$, revealing $A$ also reveals part of $D$, which costs
($b<d$). The fix is to give up exactly opposite residuals and allow *proportional* ones, $(W,-\kappa W)$. These come from
revealing $\kappa S_1+S_2$. The cross terms then cancel in the **weighted** power sum $\kappa v_1+v_2$. The AM–GM step
$v_1v_2\le(\kappa v_1+v_2)^2/(4\kappa)$ loses a factor $(1+\kappa)^2/(4\kappa)$. That loss is recovered exactly in the
Jacobian of the map $(V_1,V_2)\mapsto(V_1-V_2,\kappa V_1+V_2)$. The net effect replaces the residual variance by the
geometric mean of the two residual variances. Optimising over $\kappa$ gives $\sqrt{Q_1Q_2}/2$.

## Claims

Throughout, $\sigma_1^2=\sigma_2^2=N$ unless stated otherwise, $T:=P+N$, logarithms are base 2, and
$$
d=\frac{Q_1+Q_2}{4},\qquad b=\frac{Q_1Q_2}{Q_1+Q_2},\qquad g=\frac{\sqrt{Q_1Q_2}}{2},\qquad b\le g\le d,
$$
with equality throughout iff $Q_1=Q_2$. $F$ is the profile defined in Claim 1 of `2026-12-12-codex-new-r1-b.md`.

1. **[proved]** *(Independent check of codex Claim 1, symmetric case.)* The converse $C_0\le F(b)$ and the achievability
   $C_0\ge F(d)$ of `2026-12-12-codex-new-r1-b.md` are correct. Every step is re-derived in Details. Hence for
   $Q_1=Q_2=Q$, $N_1=N_2=N$: $C_0=F(Q/2)$, which equals KELW's lower bound $R_0$ (eq. (18)–(19) of the published
   version). Consequently the quantity $C_0-R_{\text{Sup-DPC}}$ in Claim 4 of `2026-12-12-gemini-b1.md` is identically
   $0$. The $\tfrac14\log_2(5/4)$ figure there is only the gap of that file's outer bound $R_{\rm CN}$.
2. **[proved]** *(Weighted-genie outer bound.)* Let $N_1=N_2=N$. For every $\kappa>0$ and every
   $0<q\le q_{\max}(\kappa):=Q_1Q_2/(\kappa^2Q_1+Q_2)$,
   $$
   C_0\le \frac12\log_2\frac{T+\kappa q}{2\sqrt{\kappa qN}}.
   $$
   More generally, for every $\rho\in[-1,1)$,
   $$
   C_0\le \frac14\log_2\frac{(1+\kappa)^2(T+\kappa q)^2}{4\kappa\,\big[(1+\kappa)^2q+2N(1-\rho)\big]\,N(1+\rho)/2}.
   $$
   With $\kappa=1$ this is exactly codex's bound $F(\cdot)$.
3. **[proved]** *(Geometric-mean bound.)* If $g\ge N$, then
   $$
   C_0\le F(g)=\begin{cases}\tfrac12\log_2\dfrac{T+g}{2\sqrt{gN}},& N\le g<T,\\[2mm] \tfrac14\log_2(T/N),& g\ge T.\end{cases}
   $$
   Since $F$ is nonincreasing and $g\ge b$, this is never weaker than codex's $F(b)$ in this range. It is strictly
   stronger when $Q_1\ne Q_2$ and $b<T$.
4. **[proved]** *(Exact capacity: time sharing.)* If $N_1=N_2=N$ and $\sqrt{Q_1Q_2}\ge 2(P+N)$, then
   $$C_0(P,Q_1,Q_2,N,N)=\tfrac14\log_2(1+P/N).$$
   Example: $C_0(4,1,100,1,1)=\tfrac14\log_2 5\approx0.58048$. Codex's condition fails here ($b=100/101<5$), and the
   other exact regimes on record (KELW limits, Gemini's unequal-noise Claim 1) do not apply.
5. **[proved]** *(Sandwich for the time-sharing region.)* For equal noises let $\mathcal T=\{C_0=\tfrac14\log_2(1+P/N)\}$.
   Then
   $$\{\sqrt{Q_1Q_2}\ge 2(P+N)\}\subseteq\mathcal T\subseteq\{Q_1+Q_2\ge 4(P+N)\}.$$
   The two sets coincide iff $Q_1=Q_2$. In that case $\mathcal T=\{Q\ge 2(P+N)\}$ exactly.
6. **[heuristic / numerical]** At $(P,N,Q_1)=(4,1,1)$, a single common Gel'fand–Pinsker layer
   $U_0=X_0+a_1S_1+a_2S_2$ (exact Gaussian mutual informations, $a_1,a_2$ optimised) superposed on time-shared private
   DPC beats time sharing for $Q_2\le 30$ and fails to for $Q_2\ge 33$. Claim 4 proves time sharing optimal for
   $Q_2\ge100$. So the exact location of the boundary of $\mathcal T$ is open in a window of about $Q_2\in(31,100)$ at
   these parameters.
7. **[heuristic / numerical]** A general Gaussian-genie family (Details, item 7) contains both the weighted genie
   ($L$ of rank one) and the no-genie bound of `2026-12-12-gemini-b1.md` ($L=I$). It has arbitrary residual covariance
   $0\preceq K\preceq\operatorname{diag}(Q_1,Q_2)$, a noise correlation $\rho$, an LMMSE (Costa-type) term, and the
   input correlations eliminated as $\sup_{P,r}\inf_{K,\rho}$. It improves on the weighted-genie bound by at most
   $8\times10^{-4}$ bit at the four test points. At $(P,Q_1,Q_2,N)=(10,2,20,1)$ the bracket is
   $[0.93336,\,0.99675]$. Within this genie/coupling/Fano-sum method the remaining asymmetric gap therefore looks
   intrinsic.

## Details

**1. Check of codex Claim 1.** (Notation as in that file.) Let $A=(S_1+S_2)/2$, $D=(S_1-S_2)/2$, and
$D=\frac{Q_1-Q_2}{Q_1+Q_2}A+B$ with $B\perp A$ and $\operatorname{Var}B=b$. Realise $B=B_0+L$ with independent parts
of variances $q$ and $b-q$. The state law is unchanged, so $C_0$ is unchanged. A genie $G=(A^n,L^n)$ given to both
decoders cannot lower the rate. After known shifts, $V_1=X^n+B_0^n+Z_1^n$ and $V_2=X^n-B_0^n+Z_2^n$. Since each
decoder's error probability depends only on the law of $(M,S_1^n,S_2^n,Z_k^n)$, any coupling of $(Z_1,Z_2)$ with the
correct marginals may be used.

- *Fano:* $nR\le I(M;V_k|G)+n\epsilon_n$, because $M\perp G$.
- *Positive terms:* the sum of the two normalised second moments is $2(P'+q+N)$. The $\pm2\mathbb E\langle X,B_0\rangle$
  terms cancel. Terms involving $Z$ vanish because $Z\perp(X,B_0)$. The two marginal Gaussian max-entropy bounds and
  concavity of $\log$ then give $\le n\log(2\pi e(T+q))$.
- *Negative term:* $(V_1,V_2)=(H+J,H-J)$, so $h(V_1,V_2|M,G)=n+h(J|M,G)+h(H|J,M,G)$.
  Here $J=B_0+Z_e\perp(M,G)$, and $h(H|J,M,G)\ge h(X+Z_c|X,B_0,Z_e,M,G)=h(Z_c)$.
- *Noise split:* $e=(N-q)^+/2$ and $c=N-e$ give $2\sqrt{c(q+e)}=N+q$ for $q\le N$, and $=2\sqrt{Nq}$ for $q>N$.

All of these steps check out. The optimal genie size is $q=\min(b,T)$, because $(T+q)/(N+q)\downarrow$ and
$(T+q)/(2\sqrt{Nq})$ is minimised at $q=T$.

For the achievability I verified the closed-form branch values. With $t=\min(P,(d-N)^+)$ they are:
- $d\le N$: $\tfrac12\log\frac{T+d}{N+d}$;
- $N<d<T$: $\tfrac12\log\frac{T+d}{2d}+\tfrac14\log\frac dN=\tfrac12\log\frac{T+d}{2\sqrt{dN}}$;
- $d\ge T$: $0+\tfrac14\log(T/N)$.

The scheme is KELW's (published Theorem 4, eqs. (18)–(23)): a common DPC layer on $A$ plus private DPC layers that
alternate between the users. At $Q_1=Q_2$, $A\perp D$ and $b=d=Q/2$. Numerical spot check: at
$(P,Q,N)=(13,12,1)$, $F(6)=\tfrac12\log_2(20/(2\sqrt6))=1.01472$ and KELW's
$R_0=\tfrac12\log_2(20/12)+\tfrac14\log_2 6=1.01472$. In `2026-12-12-gemini-b1.md`, $R_{\rm Sup\text{-}DPC}(P,Q,\sigma^2)$
equals $F(Q/2)$ after normalisation. So that file's lower bound is the capacity in the symmetric case, and its
$\tfrac14\log_2(5/4)$ "exact gap" belongs to $R_{\rm CN}$ alone. This corrects how Claim 4 there should be read; its
literal inequalities remain true.

**2. Weighted genie.** Fix $\kappa>0$ and $0<q\le q_{\max}(\kappa)$. Put $G_0=\kappa S_1+S_2$, with
$\operatorname{Var}G_0=\kappa^2Q_1+Q_2$, and $a=\kappa Q_1/(\kappa^2Q_1+Q_2)$. Then $W:=S_1-aG_0\perp G_0$ and
$\operatorname{Var}W=q_{\max}(\kappa)$.

*Realisation.* On an enlarged space draw independent $G_0$, $W_0\sim\mathcal N(0,q)$ and
$L\sim\mathcal N(0,q_{\max}-q)$. Set $S_1=aG_0+W_0+L$ and $S_2=G_0-\kappa S_1=(1-\kappa a)G_0-\kappa W_0-\kappa L$.
The pair $(S_1,S_2)$ is jointly Gaussian with the original covariance:
- $\operatorname{Var}S_1=a^2(\kappa^2Q_1+Q_2)+q_{\max}=Q_1$;
- $\operatorname{Cov}(S_1,S_2)=\operatorname{Cov}(S_1,G_0)-\kappa Q_1=a(\kappa^2Q_1+Q_2)-\kappa Q_1=0$;
- $\operatorname{Var}S_2=\operatorname{Var}G_0-2\kappa\operatorname{Cov}(S_1,G_0)+\kappa^2Q_1=Q_2$.

*Genie and outputs.* Give $G=(G_0^n,L^n)$ to both decoders and couple $Z_1=Z$, $Z_2$ with correlation $\rho$. After
subtracting known shifts,
$$V_1=X^n+W_0^n+Z_1^n,\qquad V_2=X^n-\kappa W_0^n+Z_2^n .$$
By Fano and $M\perp G$,
$2n(R-\epsilon_n)\le h(V_1|G)+h(V_2|G)-h(V_1,V_2|M,G)$.

*Positive terms.* Put $v_k=\frac1n\mathbb E\|V_k\|^2$ and $c=\frac1n\mathbb E\langle X^n,W_0^n\rangle$. The input may
depend on the whole state. The noise is independent of $(X,W_0)$, so
$$v_1=P'+q+N+2c,\qquad v_2=P'+\kappa^2q+N-2\kappa c .$$
Hence $\kappa v_1+v_2=(1+\kappa)(P'+N+\kappa q)\le(1+\kappa)(T+\kappa q)$: **the unknown $c$ cancels**. With the
Gaussian max-entropy bound and $4\kappa v_1v_2\le(\kappa v_1+v_2)^2$,
$$h(V_1|G)+h(V_2|G)\le \frac n2\log\Big[(2\pi e)^2\frac{(1+\kappa)^2(T+\kappa q)^2}{4\kappa}\Big].$$

*Negative term.* The linear map $(V_1,V_2)\mapsto(\Delta,\Sigma):=(V_1-V_2,\kappa V_1+V_2)$ has determinant
$-(1+\kappa)$ per coordinate, so $h(V_1,V_2|M,G)=h(\Delta,\Sigma|M,G)-n\log(1+\kappa)$. Here
$$\Delta=(1+\kappa)W_0+Z_1-Z_2,\qquad \Sigma=(1+\kappa)X+\kappa Z_1+Z_2 .$$
Then
$$h(\Delta,\Sigma|M,G)\ge h(\Delta)+h(\kappa Z_1+Z_2\mid Z_1-Z_2).$$
To see this, use $W_0\perp(M,G)$ and $(Z_1,Z_2)\perp(M,G,W_0,X)$, and condition the second term additionally on
$(X,W_0)$, which together with $\Delta$ determine $Z_1-Z_2$. A Gaussian computation gives:
- $\operatorname{Var}\Delta=(1+\kappa)^2q+2N(1-\rho)$;
- $\operatorname{Var}(\kappa Z_1+Z_2|Z_1-Z_2)=N(1+\kappa)^2(1+\rho)/2$, using
  $\kappa^2+1+2\kappa\rho-\frac{(\kappa-1)^2(1-\rho)}{2}=\frac{(1+\kappa)^2(1+\rho)}{2}$.

Combining the two terms gives the general-$\rho$ bound in Claim 2.

*The $\rho=1$ case.* Here $Z_1=Z_2$, so $\Delta=(1+\kappa)W_0$ and $\Sigma=(1+\kappa)(X+Z)$. Directly,
$h(\Delta,\Sigma|M,G)\ge 2n\log(1+\kappa)+h(W_0)+h(Z)$. Hence
$$2R\le \tfrac12\log\frac{(1+\kappa)^2(T+\kappa q)^2}{4\kappa}-\log(1+\kappa)-\tfrac12\log(qN)=\log\frac{T+\kappa q}{2\sqrt{\kappa qN}} .$$

**3.** Put $q'=\kappa q$. This ranges over $(0,\kappa q_{\max}(\kappa)]$, and
$\max_\kappa \kappa Q_1Q_2/(\kappa^2Q_1+Q_2)=\sqrt{Q_1Q_2}/2=g$, attained at $\kappa=\sqrt{Q_2/Q_1}$ (AM–GM:
$\kappa^2Q_1+Q_2\ge2\kappa\sqrt{Q_1Q_2}$). So $C_0\le\frac12\log\frac{T+q'}{2\sqrt{q'N}}$ for every $q'\in(0,g]$. The
map $q'\mapsto (T+q')/\sqrt{q'}$ is decreasing on $(0,T]$ and increasing after, so the best choice is $q'=\min(g,T)$.
That gives $F(g)$ on $g\ge N$, using $F$'s middle and last branches. Moreover $g\ge b$ because
$Q_1+Q_2\ge2\sqrt{Q_1Q_2}$, and $F$ is nonincreasing.

**4.** If $g\ge T$, Claim 3 gives $C_0\le\frac14\log(T/N)$. Time sharing achieves this: in each half-block, use a Costa
code for one receiver with full power $P$, at rate $\frac12\cdot\frac12\log(1+P/N)$ per receiver per half; this is
KELW's $R_{\rm TS}$. Example check: at $(4,1,100,1,1)$, $g=5=T$.

**5.** The first inclusion is Claim 4. For the second, if $d<T$ then $C_0\ge F(d)>\frac14\log(T/N)$.
- If $N<d<T$, strict inequality is $(T+d)^2>4dT$, i.e. $(T-d)^2>0$.
- If $d\le N$, then $F(d)\ge F(N)=\frac12\log\frac{T+N}{2N}>\frac14\log\frac TN$, because $(T+N)^2>4TN$ for $P>0$.

So $C_0\ne$ TS. When $Q_1=Q_2$, $g=d$.

**6, 7. Numerics.** The code is in this directory:
- `kappa_genie_numerics.py` — `lb_sup` (Claim 6 scheme), `ub_kappa` (grid over $\log\kappa\in[-4,4]$,
  $q\in(0,q_{\max}]$, $\rho\in(-1,1]$).
- `general_genie_numerics.py` — Claim 7. The genie is $G=S+N'$, so $\operatorname{Cov}(S|G)=\Sigma^{1/2}L\Sigma^{1/2}$
  with $0\preceq L\preceq I$. The input–residual correlation is $c=\Sigma^{1/2}L\Sigma^{-1/2}r$, where
  $r_k=\frac1n\sum\mathbb E[X_iS_{k,i}]$. This holds because $X\perp N'$ given $S$, which is what makes
  $\sup_r\inf_{L,\rho}$ legitimate. The LMMSE term is the one in `2026-12-12-gemini-b1.md`, applied to the component of
  the residual orthogonal to $W_1-W_2$. Only $P'=P$ was scanned. The sup over $r$ is a $6\times16$ grid and the inf
  uses Nelder–Mead with many starts, so these values are not certified.

Outputs (equal noise $N=1$):

| $(P,Q_1,Q_2)$ | $F(d)$ | $F(b)$ (codex UB) | LB_sup | UB weighted genie | UB general genie |
|---|---|---|---|---|---|
| (1,1,1) | 0.36848 | 0.36848 | 0.36848 | 0.36848 | 0.36848 |
| (3,1,3) | 0.66096 | 0.72029 | 0.67018 | 0.69327 | 0.69273 |
| (10,2,20) | 0.90734 | 1.12444 | 0.93336 | 0.99699 | 0.99675 |
| (10,1,50) | 0.86486 | 1.29841 | 0.87377 | 0.97545 | — |
| (20,4,100) | 1.09808 | 1.33162 | 1.10210 | 1.14662 | — |
| (4,1,30) | 0.58048 | 0.80032 | 0.58072 | 0.61320 | 0.61241 |
| (4,1,100) | 0.58048 | 0.79487 | 0.58048 | 0.58048 (exact) | — |

Claim 6 scan, $(P,N,Q_1)=(4,1,1)$, value LB_sup $-$ TS:

| $Q_2$ | 16 | 20 | 25 | 30 | 33 | 36 | 40 | 50 |
|---|---|---|---|---|---|---|---|---|
| LB_sup $-$ TS | 0.02007 | 0.00930 | 0.00268 | 0.00025 | 0 | 0 | 0 | 0 |

These rows establish nothing beyond the listed values at these parameters. In particular, "0" means the local optimiser
found no scheme in this family that beats time sharing, not that none exists.

## Verification

- Claims 1–5: every algebraic identity was re-derived by hand, including the realisation covariances, the Jacobian, the
  conditional variance identity and the AM–GM step. The general-$\rho$ formula was spot-checked numerically against the
  $\rho=1$ closed form and against codex's $F$ at $\kappa=1$, where it gives $(T+q)/(N+q)$ for $q\le N$ at the optimal
  $\rho$. The `ub_kappa` grid minimum agrees with $F(g)$ to $\le 3\times10^{-4}$ wherever $g\ge N$ (table).
- No Lean formalisation. The converse needs vector Gaussian maximum entropy and Fano for continuous outputs with a genie,
  which is beyond the current `Bridge` toolkit in reasonable time. The problem has `lean_status: pending` and no frozen
  statement, so no formal resolution is possible yet.
- Primary source: KELW, *IEEE Trans. Inf. Theory* 53(5):1814–1827, May 2007. I read the published version (author PDF
  at sia.mit.edu, text extracted): Theorem 3 upper bounds $R^+_{\rm I},R^+_{\rm II}$ (eqs. (14)–(15)), Theorem 4 lower
  bound (18)–(19), Corollary 1 (high SINR), and Theorems 5–6 (correlated interferences). Neither KELW upper bound uses a
  state-combination genie with input-correlation cancellation. Their Fig. 5–6 discussion and the remark "the obvious
  generalizations do not [improve]" confirm that the finite-SNR symmetric case was open in the published paper.

## Dead ends

1. **Weighted genie with unequal noises.** Here $Z_1=Z_2$ is impossible, so $\Sigma$ keeps a noise part correlated with
   $Z_1-Z_2$ and the bound degrades. I minimised the $\kappa$-family over $(\kappa,q,\rho)$ at $Q_1=Q_2=10^6$. The
   bound stays well above the BC-DPC limit of `2026-12-12-gemini-b1.md` Claim 2:
   - $(P,N_1,N_2)=(10,1,4)$: $0.8649$ vs $0.6699$;
   - $(100,1,4)$: $1.6646$ vs $1.5694$;
   - $(3,1,2)$: $0.5000$ vs $0.4205$.

   The conditional-EPI argument there is the right tool for unequal noises. The sum-Fano/genie method cannot see the
   degradedness.
2. **Matching the weighted genie with a scheme.** The genie that is tight in the converse reveals
   $\sqrt{Q_2}\bar S_1+\sqrt{Q_2}\bar S_2$, where $\bar S_k=S_k/\sqrt{Q_k}$. In the matching scheme the common component
   $\bar A=(\bar S_1+\bar S_2)/2$ enters the two outputs with *different gains* $\sqrt{Q_1}$ and $\sqrt{Q_2}$. A single
   common DPC layer cannot cancel differently scaled copies; this is the scaled-state problem of KELW Sec. IV-B. The
   converse gets this cancellation for free because the genie hands $\bar A$ over. This is the precise obstruction to
   closing the asymmetric gap with the present tools.
3. **General (non-proportional) Gaussian genies.** These are Claim 7. With non-proportional residuals the cross terms
   $c_1,c_2$ no longer cancel in any weighted sum, and taking the worst case over $c$ costs more than the extra freedom
   gains. Numerically the gain is under $10^{-3}$ bit.

## References

- Prior attempts: `2026-12-12-codex-new-r1-b.md` (Claim 1 verified; Claims 2–5 here extend it), `2026-12-12-gemini-b1.md`
  (Claim 4 there reinterpreted, since its lower bound is the symmetric capacity; Claims 2–3 there are consistent with,
  and at high SNR stronger than, the weighted genie).
- A. Khisti, U. Erez, A. Lapidoth, G. W. Wornell, "Carbon copying onto dirty paper," IEEE Trans. Inf. Theory, 53(5),
  1814–1827, 2007 (published version read).
- S. Rini, S. Shamai (Shitz), "On the capacity of the carbon copy onto dirty paper channel," IEEE Trans. Inf. Theory,
  63(9), 5907–5922, 2017 (arXiv:1707.02398). I read only the abstract. It gives constant-gap results (3 bits for
  i.i.d. states, 4 bits for scaled states) and no exact finite-SNR regime.
- M. H. M. Costa, "Writing on dirty paper," IEEE Trans. Inf. Theory, 29(3), 439–441, 1983.
- Novelty check: the KELW published text (all of Sec. IV and Appendices III–V headings), both earlier attempts, and the
  searches recorded in `2026-12-12-codex-new-r1-b.md`. I found no weighted ($\kappa\ne1$) genie or geometric-mean
  time-sharing threshold in these sources. The Rini–Shamai abstract claims only constant gaps, but I did not read its
  full text, so priority is not established. No priority claim.
