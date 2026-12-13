---
problem: quantum-channel-discrimination-chernoff
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The amortized root fidelity of a channel pair is a finite convex program. It is the minimum, over all
trace-one complex $d_A\times d_A$ matrices $X$ (not only states), of $\|\mathrm{Tr}_B(W_1XW_0^\dagger)\|_1$. The channel fidelity
is the same minimum taken over states. So the known adaptive Chernoff converse
$\xi_{\rm adap}\le\widetilde D^{\mathcal A}_{1/2}$ (Wilde–Berta–Hirche–Kaur), previously not known to be computable, becomes an
SDP. The same holds for the Pereira–Banchi–Pirandola minimum relative fidelity at any input fidelity.
Consequences are a sufficient criterion for $\xi_{\rm adap}=\xi_{\rm par}$ with an exact single-letter value, a closed form
when one channel is an isometry, and an explicit 1-D formula for the depolarizing-versus-amplitude-damping benchmark.
For that benchmark the new converse is far below the Katariya–Wilde geometric-fidelity bound. Together with the
single-letter Chernoff lower bound it gives narrow brackets for $\xi_{\rm adap}$ at several parameters, e.g.
$\xi_{\rm adap},\xi_{\rm par}\in[0.3237,0.3242]$ at $(p,\gamma)=(0.5,0.3)$. The general formula remains open. The codex flagged
examples show that the amortized-fidelity converse is not tight in general.

## Approach

I read `2026-12-12-codex-new-r1-d.md` (the only earlier attempt) and checked its argument. Its key
mechanism is that, for pure conditional states with overlap $z$, the experimenter can realize any trace-one
"transfer operator" $X=\mathrm{Tr}_R|v\rangle\langle u|/z$ with $z\|X\|_1\le 1$. The same mechanism applies to Uhlmann purifications
of arbitrary channels. Fidelity is the one divergence for which Uhlmann's theorem turns a mixed-state
step into a pure-state step, so I applied the mechanism to the amortized root fidelity, the quantity behind
the known fidelity converse. The problem's concrete target, depolarizing versus amplitude damping, is then
reduced to a one-variable convex minimization.

Notation. $\mathcal N_b$ has Kraus operators $\{K^b_k\}$ and Stinespring isometry $W_b=\sum_k K^b_k\otimes|k\rangle_E$, with a common $E$
obtained by padding with zeros. Define the linear map
$$\Gamma(X)=\mathrm{Tr}_B\big(W_1XW_0^\dagger\big)=\sum_{k,l}\mathrm{Tr}\big(K^{0\dagger}_kK^1_lX\big)\,|l\rangle\langle k|\in L(E).$$
Its trace norm does not depend on the Kraus representations. $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ is the root fidelity.
$F_A(\mathcal N_0,\mathcal N_1)=\inf F((\mathrm{id}_R\otimes\mathcal N_0)\rho,(\mathrm{id}_R\otimes\mathcal N_1)\sigma)/F(\rho,\sigma)$ over all finite $R$ and states $\rho_{RA},\sigma_{RA}$ with $F(\rho,\sigma)>0$.
$F(\mathcal N_0,\mathcal N_1)=\inf_{\psi_{RA}}F(\mathcal N_0(\psi),\mathcal N_1(\psi))$ is the root channel fidelity. In the language of
Wilde–Berta–Hirche–Kaur, $\widetilde D^{\mathcal A}_{1/2}(\mathcal N_0\|\mathcal N_1)=-2\ln F_A$. Logs are natural.

## Claims

1. **[proved]** (Amortized fidelity is an SDP.) (a) $F_A(\mathcal N_0,\mathcal N_1)=\min_{X\in M_{d_A}(\mathbb C),\ \mathrm{Tr}X=1}\|\Gamma(X)\|_1$, while
   $F(\mathcal N_0,\mathcal N_1)=\min_{\rho\ \text{state}}\|\Gamma(\rho)\|_1$. (b) More generally, the PBP minimum relative fidelity at input
   fidelity $f\in(0,1]$ is $\min\{\|\Gamma(X)\|_1:\mathrm{Tr}X=1,\ \|X\|_1\le 1/f\}$. (c) Hence every adaptive protocol has
   $F(\rho_n,\sigma_n)\ge F_A^n$ and $P^{\rm adap}_e(n)\ge F_A^{2n}/4$, so $\xi_{\rm adap}\le-2\ln F_A$. The optimum is attained with a
   reference of dimension $d_A$ and pure inputs. $F_A=0$ iff $I\notin\mathrm{span}\{K^{0\dagger}_kK^1_l\}$, which recovers the
   Duan–Feng–Ying / Yu–Zhou dichotomy.
2. **[proved]** (Fidelity-tight criterion.) Always $-\ln F(\mathcal N_0,\mathcal N_1)\le\xi_{\rm par}\le\xi_{\rm adap}\le-2\ln F_A$. Suppose some state $\rho^\star$
   attains $\min_{\mathrm{Tr}X=1}\|\Gamma(X)\|_1$ (so $F_A=F(\mathcal N_0,\mathcal N_1)$), and suppose one of the two outputs on the purification of $\rho^\star$
   is pure. Then $\xi_{\rm adap}=\xi_{\rm par}=-2\ln F_A$, attained by i.i.d. copies of that purification. More generally the
   conclusion holds whenever the single-letter Chernoff exponent at some input equals $-2\ln F_A$.
3. **[proved]** (Isometric alternative.) If $\mathcal N_1(\cdot)=V\cdot V^\dagger$ is an isometry, put $a_k=\mathrm{vec}(V^\dagger K^0_k)$,
   $G=\sum_ka_ka_k^\dagger$ and $c=\mathrm{vec}(I)$. Then $F_A^2=1/(c^\dagger G^+c)$ if $c\in\mathrm{range}\,G$ and $F_A=0$ otherwise. The minimizer is
   $X^\star=\mathrm{mat}(G^+c)/(c^\dagger G^+c)$. Also $\xi_{\rm par}\ge-2\ln F(\mathcal N_0,\mathcal V)$, and $\xi_{\rm adap}\le\ln(c^\dagger G^+c)$. If $X^\star\ge0$, then
   $\xi_{\rm adap}=\xi_{\rm par}=\ln(c^\dagger G^+c)$. Example: dephasing $\mathcal Z_q$ versus the rotation $e^{-i\theta Z/2}$ has
   $F_A^2=q(1-q)/(q\cos^2\tfrac\theta2+(1-q)\sin^2\tfrac\theta2)$, with non-Hermitian minimizer unless $q=\tfrac12$ or $\sin\theta=0$.
4. **[proved]** (Depolarizing $\mathcal D_p$ vs amplitude damping $\mathcal A_\gamma$.) Put $a^2=1-3p/4$, $b^2=p/4$, $t=\sqrt{1-\gamma}$, and
   $$f(x)=\sqrt{a^2(1-(1-t)x)^2+b^2(1-(1+t)x)^2}+b\sqrt{2\gamma}\,|x|.$$
   Then $F_A=\min_{x\in\mathbb R}f(x)$ and $F(\mathcal D_p,\mathcal A_\gamma)=\min_{x\in[0,1]}f(x)$. For $\gamma<1$, $F_A<F$ iff
   $a^2(1-t)-b^2(1+t)>b\sqrt{2\gamma}\sqrt{a^2+b^2}$ (the minimizer leaves $[0,1]$ through $x=1$). At $\gamma=1$, $\xi_{\rm adap}=\xi_{\rm par}=-\ln(p/2)$.
5. **[heuristic]** (numerical, SDP/optimizer tolerance) For the benchmark, the table under Details brackets $\xi_{\rm adap}$
   and $\xi_{\rm par}$ between an explicit single-letter Chernoff value and $-2\ln F_A$. Example brackets are
   $[0.3237,0.3242]$ at $(0.5,0.3)$, $[0.0579,0.0600]$ at $(0.1,0.1)$ and $[0.1835,0.1867]$ at $(0.3,0.1)$. There, adaptivity can gain
   at most $5\cdot10^{-4}$, $2\cdot10^{-3}$ and $3\cdot10^{-3}$ nats. The Katariya–Wilde geometric bound is $0.338$, $0.106$ and $0.210$ there.
6. **[proved]** (Not tight in general.) For both codex flagged examples, $-2\ln F_A$ is strictly larger than the valid
   converse $-\ln c_2$ ($2.773>2.303$ and $8.326>2.837$). So the amortized-fidelity converse does not give
   $\xi_{\rm adap}$ in general, even for pairs with pure conditional states.
7. **[conjectural]** For an isometric alternative (Claim 3), $\xi_{\rm adap}=-2\ln F_A=\ln(c^\dagger G^+c)$ even when $X^\star\not\ge0$.

## Details

**1. Proof.** *Pure-pair lemma.* Let $u,v\in H_R\otimes H_A$ be unit vectors and $Y=\mathrm{Tr}_R|v\rangle\langle u|$. The outputs are the $E$-marginals
of $(I\otimes W_0)u$ and $(I\otimes W_1)v$, both purified on the same $E$. By Uhlmann,
$$F\big((\mathrm{id}\otimes\mathcal N_0)(u),(\mathrm{id}\otimes\mathcal N_1)(v)\big)=\max_{U\in U(E)}|\langle u|(I_R\otimes W_0^\dagger(I_B\otimes U)W_1)|v\rangle|=\max_U|\mathrm{Tr}_E(U\,\Gamma(Y))|=\|\Gamma(Y)\|_1.$$
The middle step is $\langle u|(I\otimes M)|v\rangle=\mathrm{Tr}_A(MY)$, followed by cyclicity through $B\otimes E$. The last step is trace-norm duality.

*Lower bound $F_A\ge\varphi:=\inf_{\mathrm{Tr}X=1}\|\Gamma(X)\|_1$.* Let $z=F(\rho,\sigma)>0$. Uhlmann gives purifications $u,v$ on $R'RA$ with $\langle u|v\rangle=z$.
Fidelity is monotone under $\mathrm{Tr}_{R'}$, so the lemma gives $F(\mathcal N_0\rho,\mathcal N_1\sigma)\ge\|\Gamma(\mathrm{Tr}_{R'R}|v\rangle\langle u|)\|_1=z\|\Gamma(X)\|_1$. Here
$X=\mathrm{Tr}_{R'R}|v\rangle\langle u|/z$ has $\mathrm{Tr}X=\langle u|v\rangle/z=1$.

*Upper bound.* Given trace-one $X$ with $m=\|X\|_1\ge1$, write the SVD $X/m=\sum_i s_i|x_i\rangle\langle y_i|$ with $\sum s_i=1$. Set
$u=\sum_i\sqrt{s_i}|i\rangle|y_i\rangle$ and $v=\sum_i\sqrt{s_i}|i\rangle|x_i\rangle$. These are unit vectors with $\mathrm{Tr}_R|v\rangle\langle u|=X/m$ and $\langle u|v\rangle=1/m>0$. The
ratio is then $\|\Gamma(X)\|_1$ exactly. The infimum over the affine set is attained, since the image of an affine set
under the linear map $\Gamma$ is closed. It is an SDP via $\|M\|_1=\min\{\tfrac12(\mathrm{Tr}P+\mathrm{Tr}Q):\big[\begin{smallmatrix}P&M\\M^\dagger&Q\end{smallmatrix}\big]\ge0\}$.

*Channel fidelity.* For $u=v=\psi_\rho$ we get $Y=\rho$, and every state arises this way. This matches the known SDP
(Katariya–Wilde Prop. 55).

*(b).* Pure pairs with overlap $z\ge f$ give $X$ with $\|X\|_1\le 1/z\le1/f$, and mixed pairs reduce to pure ones as above.
Conversely, a trace-one $X$ with $\|X\|_1\le1/f$ is realized at overlap exactly $f$. Use the SVD vectors of $fX$ (total
weight $f\|X\|_1\le1$) and pad $u,v$ by $\sqrt{1-f\|X\|_1}$ times unit vectors in two further, mutually orthogonal reference
slots. These slots contribute nothing to $\mathrm{Tr}_R|v\rangle\langle u|$ or to $\langle u|v\rangle$. (This is the codex padding construction.)

*(c).* An adaptive protocol starts from equal states. Each channel use multiplies the fidelity by at least $F_A$,
and each interleaved CPTP map does not decrease it. The error bound
$P_e\ge\tfrac12(1-\sqrt{1-F^2})\ge F^2/4$ (Fuchs–van de Graaf) gives the exponent. *Zero test:* $\varphi=0$ iff the affine
hyperplane $\{\mathrm{Tr}X=1\}$ meets $\ker\Gamma=\{X:\mathrm{Tr}(K^{0\dagger}_kK^1_lX)=0\ \forall k,l\}$. That happens iff $I\notin\mathrm{span}\{K^{0\dagger}_kK^1_l\}$.

**2. Proof.** Take $\psi$ to be the purified minimizer of the channel fidelity. The lower bound
$\xi_{\rm par}\ge C(\mathcal N_0\psi,\mathcal N_1\psi)\ge-\ln Q_{1/2}\ge-\ln F(\mathcal N_0\psi,\mathcal N_1\psi)=-\ln F(\mathcal N_0,\mathcal N_1)$ uses i.i.d. inputs,
Audenaert et al./Nussbaum–Szkoła, and $\mathrm{Tr}\sqrt\rho\sqrt\sigma\le\|\sqrt\rho\sqrt\sigma\|_1$. Next, if $\psi$ is pure and $\sigma$ is arbitrary, then for $s\in(0,1)$ we have
$Q_s=\langle\psi|\sigma^{1-s}|\psi\rangle\ge\langle\psi|\sigma|\psi\rangle$ (since $\sigma\le I$), with infimum $F(\psi,\sigma)^2$ as $s\to0$. So $C=-2\ln F(\psi,\sigma)$. Under
the hypotheses, the purified $\rho^\star$ input gives $C=-2\ln F(\mathcal N_0\psi^\star,\mathcal N_1\psi^\star)=-2\ln\|\Gamma(\rho^\star)\|_1=-2\ln F_A$, which equals the
Claim 1(c) converse.

**3. Proof.** $\Gamma(X)$ is a single column $(\langle a_k,x\rangle)_k$ with $x=\mathrm{vec}X$, so $\|\Gamma(X)\|_1^2=x^\dagger Gx$ and $\mathrm{Tr}X=c^\dagger x$. If
$c=Gg$ with $g=G^+c$, then by Cauchy–Schwarz in the $G$-seminorm $1=|g^\dagger Gx|^2\le(c^\dagger G^+c)(x^\dagger Gx)$, with equality at $x\propto G^+c$.
If $c\notin\mathrm{range}\,G$, then some $x\in\ker G$ has $c^\dagger x=1$. The $V$-output on any purified input is pure, so Claim 2 applies
whenever $X^\star\ge0$, and the single-letter parallel exponent equals $-2\ln F(\mathcal N_0,\mathcal V)$ exactly. *Dephasing vs rotation:* only diagonal
entries of $X$ matter. Put $\alpha=e^{-i\theta/2}x_1$, $\beta=e^{i\theta/2}x_2$, $s=\alpha+\beta$, $d=\alpha-\beta$. One minimizes $(1-q)|s|^2+q|d|^2$ subject to
$\cos\tfrac\theta2\,s+i\sin\tfrac\theta2\,d=1$, which gives the formula. The optimal $x_1$ has phase $\tfrac\theta2-\arctan(\tfrac{1-q}{q}\tan\tfrac\theta2)\ne0$ in general. Numerically
(Part B) $F_A=0.7690<F=0.8541$ for $(q,\theta)=(0.2,0.7)$. The closed form agrees with the SDP to $10^{-6}$ on five
pairs. Depolarizing vs identity returns the known $-\ln(1-3p/4)$, a consistency check against the
teleportation-covariance result of Pirandola–Laurenza–Lupo–Pereira.

**4. Proof.** Both channels are covariant under $R_\phi=\mathrm{diag}(1,e^{i\phi})$. The Kraus sets transform unitarily
($R^\dagger K^{\mathcal A}_1R=e^{i\phi}K^{\mathcal A}_1$, and $\sigma_x,\sigma_y$ rotate into each other). So $\|\Gamma(R XR^\dagger)\|_1=\|\Gamma(X)\|_1$, and averaging over $\phi$
(convexity) makes $X$ diagonal without increasing the objective or leaving the feasible set (states stay states).
With $X=\mathrm{diag}(1-x,x)$, the Pauli-basis rows of $\Gamma$ are $\big(a(1-(1-t)x),0\big)$, $(0,b\sqrt\gamma x)$, $(0,ib\sqrt\gamma x)$ and $\big(b(1-(1+t)x),0\big)$. The two columns are
orthogonal, so $\|\Gamma\|_1$ is the sum of column norms, which is $f(x)$. $f$ is convex and invariant under $x\mapsto\bar x$, so real $x$
suffices. Moreover $f'(0^-)<0$, so the global minimizer is $\ge0$. Hence $F_A<F$ iff $f'(1^+)<0$, which is the stated
inequality, using $f'(1^+)=\big(b^2(1+t)-a^2(1-t)\big)/\sqrt{a^2+b^2}+b\sqrt{2\gamma}$. At $\gamma=1$, $f(x)=\sqrt{1-p/2}\,|1-x|+\sqrt{p/2}\,|x|$, which is minimized at
$x=1$ with value $\sqrt{p/2}$. Input $|1\rangle$ gives $\mathcal A_1$-output $|0\rangle$ (pure), so Claim 2 gives $-\ln(p/2)$. Gap map (Part D;
`#` marks $F_A<F$; columns $\gamma=0.05,0.15,\dots,0.95$):
```
p=0.05 ..########   p=0.15 .....#####   p=0.25 .......###   p=0.35 .........#   p>=0.45 ..........
```
In the gap region the adaptive converse is strictly weaker than the parallel fidelity converse. This suggests, but
does not prove, room for an adaptive advantage. It is the natural place to look for one.

**5. Table** (Part A; LB = single-letter Chernoff at the best purified qubit input found by Nelder–Mead with 12
starts, which is a valid achievable value since any input is allowed; UB $=-2\ln F_A$; KW $=$ geometric-fidelity
bound $-2\ln\sqrt{\widehat F}$ of Katariya–Wilde Prop. 48 and Concl. 49):

| $p$ | $\gamma$ | $F_A$ | $F$ | LB (par) | UB (adap) | $-2\ln F$ | KW |
|---|---|---|---|---|---|---|---|
| 0.1 | 0.1 | 0.97045 | 0.97045 | 0.05788 | 0.05999 | 0.05999 | 0.10648 |
| 0.1 | 0.3 | 0.93705 | 0.93705 | 0.06738 | 0.13005 | 0.13005 | 0.52682 |
| 0.1 | 0.5 | 0.82971 | 0.84732 | 0.16880 | 0.37336 | 0.33136 | 1.19462 |
| 0.1 | 0.8 | 0.54737 | 0.63589 | 0.45743 | 1.20525 | 0.90546 | 2.34909 |
| 0.1 | 1.0 | 0.22361 | 0.22361 | 2.99573 | 2.99573 | 2.99573 | 2.99573 |
| 0.3 | 0.1 | 0.91085 | 0.91085 | 0.18352 | 0.18674 | 0.18674 | 0.20959 |
| 0.3 | 0.3 | 0.90980 | 0.90980 | 0.18420 | 0.18905 | 0.18905 | 0.30637 |
| 0.3 | 0.5 | 0.88929 | 0.88929 | 0.19371 | 0.23467 | 0.23467 | 0.63907 |
| 0.3 | 0.8 | 0.75872 | 0.75872 | 0.30761 | 0.55224 | 0.55224 | 1.37992 |
| 0.5 | 0.1 | 0.83949 | 0.83949 | 0.32726 | 0.34993 | 0.34993 | 0.42053 |
| 0.5 | 0.3 | 0.85038 | 0.85038 | 0.32367 | 0.32415 | 0.32415 | 0.33778 |
| 0.5 | 0.5 | 0.84733 | 0.84733 | 0.32612 | 0.33134 | 0.33134 | 0.47989 |
| 0.5 | 0.8 | 0.79752 | 0.79752 | 0.37639 | 0.45250 | 0.45250 | 0.97389 |

The $F_A$ and $F$ columns agree between the SDP and the 1-D formula of Claim 4 to 6 digits. The UB column is a
solver value, not an interval-certified bound, hence the label. A dual certificate (or interval evaluation of
the convex 1-D $f$) would make it rigorous. The LB is conservative: the $s$-minimization only overestimates $Q_s$.

**6. Proof.** In the codex model, $z_n\le1$ and $\mathbb E z_{k+1}^2\ge c_2\,\mathbb E z_k^2$ (any trace-one $X$ is admissible in $c_2$). Hence
$P_e\ge\mathbb E z_n^2/4\ge c_2^n/4$. This lower-bound half of codex Claim 1 I re-derived independently. For flagged channels,
$\|\Gamma(X)\|_1=\sum_jp_j|\mathrm{Tr}H_jX|=:c_1$-objective. Exactly: example 1 has $F_A=c_1=\tfrac14$ (at $x=2$) and $c_2=\tfrac1{10}$; example 2 has
$F_A=4/257$ (at $x=4$) and $c_2=256/(17\cdot257)$. So $-2\ln F_A>-\ln c_2\ge\xi_{\rm adap}$ in both, and Part C reproduces the values. In these
examples the error is governed by $\mathbb E z^2$ (or higher moments, per codex), while fidelity only sees $\mathbb E z$. Jensen makes
the fidelity bound lossy whenever the conditional overlaps are spread out.

**7. Why only conjectural.** With an isometric alternative, the error is within a factor 2 of the squared fidelity
of the final states, so fidelity is the right figure of merit. The open question is whether the per-step factor
$F_A^2$ is asymptotically reachable. Write the hypothesis-0 state as an ensemble $\{\tilde u_i\}$ against the pure $v$. Steering
every component to the optimal $X^\star$ simultaneously needs $(1+\|y\|^2)\langle v|\Pi_{\mathrm{supp}\rho}|v\rangle\le1$, where $y$ encodes $X^\star-\mathrm{Tr}_R|v\rangle\langle v|$.
This can fail even when $F^2=\langle v|\rho|v\rangle$ is tiny, for instance when $v$ overlaps a low-weight eigenvector of $\rho$ strongly. Such
components behave like codex's "flags" and may force a higher-moment correction like codex's $\sup_{s\ge2}c_s$.
Ensemble freedom (and free projective pre-tests, which leave the weighted fidelity unchanged) might restore
$F_A$. I could not decide this.

## Verification

* Claim 1–4 proofs are written out above. I checked them against all numerics: the SDP over trace-one $X$
  equals the reconstructed $\|\Gamma(X_{\rm opt})\|_1$ (assert in Part A). The isometry closed form matches the SDP on 5
  pairs. The 1-D formula of Claim 4 matches the SDP on all 15 grid points. AD vs identity gives $F_A=0$, as the
  Duan–Feng–Ying criterion predicts ($I\notin\mathrm{span}\{K_0,K_1\}$).
* Code: `attempts/quantum-channel-discrimination-chernoff/amortized_fidelity.py` (numpy 2.4, scipy 1.17, cvxpy 1.9.4 with
  CLARABEL). `python3 amortized_fidelity.py` runs Parts D, A, B, C in about 3.5 min, dominated by the Chernoff
  multistart. `python3 amortized_fidelity.py D` runs the 1-D part in under a second. Parameters are in the file.
* No Lean: the problem has `lean_status: pending` (no frozen statement), and the claims are operator-analytic
  statements beyond the current `InfoTheory` Core.
* Codex attempt check: I re-derived its lower-bound half (Claim 6 above) and its example arithmetic. I did not
  independently re-verify its potential-function achievability argument beyond reading it; it looked sound to me.

Novelty check. Wilde–Berta–Hirche–Kaur (arXiv:1808.01498, Lett. Math. Phys. 2020), Prop. 21 and Cor. 23, state
$\xi\le\widetilde D^{\mathcal A}_{1/2}$. Their Remark 22 notes that the restriction to pure states "does not imply a limit on the states'
dimension", i.e. computability was left open. Katariya–Wilde (arXiv:2004.10708v2; *Quantum Inf. Process.* 2021),
Concl. 49, prefer the geometric bound because it is "efficiently computable, so that it improves as well upon the
amortized fidelity bound". I read Sec. 6.3 and Appendix L. Pereira–Banchi–Pirandola (PRL 127, 150501, 2021; I read
arXiv v1 Appendices A–C) reduce the minimum relative fidelity to a non-convex search over pure $d^2$-dimensional
pairs and give a sampling algorithm. They do not give a convex formula. Yu–Zhou (arXiv:1705.01642v3) Lemma 2 gives
only $F_A\ge\zeta>0$ when $I\in\mathrm{span}\{E_i^\dagger F_j\}$. Wilde's query-complexity paper (arXiv:2504.12989v3) uses only geometric
and Holevo channel fidelities. Web searches ("amortized fidelity" adaptive discrimination; fidelity divergence
channels SDP; relative fidelity trace norm) found no trace-one SDP formula. I believe Claims 1(a,b), 3 and 4 are
new, but the trace-one relaxation is short enough that it may exist somewhere I did not look.

## Dead ends

* *Geometric-fidelity comparison as a theorem.* I first tried to prove $-2\ln F_A\le\widehat D_{1/2}(\mathcal N_0\|\mathcal N_1)$ from
  $\widetilde D_{1/2}\le\widehat D_{1/2}$ and the Katariya–Wilde amortization collapse. This fails: the amortized differences subtract
  $\widetilde D(\rho\|\sigma)$, which is the smaller term, so the inequality does not transfer. The comparison is only numerical
  (table: always better here, often by a factor 3–9).
* *Using the fidelity converse as the answer.* For flagged isometries it is provably loose (Claim 6). So no
  general formula of the form "$-2\ln$(amortized fidelity)" can be right. The answer must involve the distribution of
  conditional overlaps, which codex's moment formula captures in its model.
* *Exact benchmark via Claim 2 for $\gamma<1$.* The only input with pure $\mathcal A_\gamma$-output is $|0\rangle$ (with trivial
  reference). $x=0$ is never the minimizer of $f$, since $f'(0^+)=-\frac{a^2(1-t)+b^2(1+t)}{\sqrt{a^2+b^2}}+b\sqrt{2\gamma}<0$ throughout the
  tested grid. So the criterion settles the benchmark only at $\gamma=1$.

## References

* Prior attempt: `attempts/quantum-channel-discrimination-chernoff/2026-12-12-codex-new-r1-d.md` (flagged-isometry
  formula, examples reused in Claim 6).
* M. M. Wilde, M. Berta, C. Hirche, E. Kaur, "Amortized channel divergence for asymptotic quantum channel
  discrimination," *Lett. Math. Phys.* 110 (2020), arXiv:1808.01498 (Prop. 21, Remark 22, Cor. 23).
* V. Katariya, M. M. Wilde, "Geometric distinguishability measures limit quantum channel estimation and
  discrimination," *Quantum Inf. Process.* 20 (2021), arXiv:2004.10708v2 (Prop. 48, Concl. 49, Prop. 55).
* J. L. Pereira, L. Banchi, S. Pirandola, "Bounding the benefit of adaptivity in quantum metrology using the
  relative fidelity," *Phys. Rev. Lett.* 127, 150501 (2021), arXiv:2104.11292.
* N. Yu, L. Zhou, "When is the Chernoff exponent for quantum operations finite?", arXiv:1705.01642v3 (Lemma 2, Thm. 1).
* R. Duan, Y. Feng, M. Ying, "Perfect distinguishability of quantum operations," *Phys. Rev. Lett.* 103, 210501 (2009).
* S. Pirandola, R. Laurenza, C. Lupo, J. L. Pereira, "Fundamental limits to quantum channel discrimination," *npj
  Quantum Inf.* 5, 50 (2019).
* K. M. R. Audenaert et al., *PRL* 98, 160501 (2007); M. Nussbaum, A. Szkoła, *Ann. Statist.* 37 (2009). Quantum Chernoff bound.
* M. M. Wilde, "Query complexity of classical and quantum channel discrimination," arXiv:2504.12989v3.
