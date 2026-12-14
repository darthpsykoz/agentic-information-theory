---
problem: compound-miso-bc-finite-state
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt proves that the Weingarten–Shamai–Kramer (WSK) DoF conjectures are exactly true within the class of linear schemes. It covers two antennas, two users and $J_1,J_2$ finite states, over real channels with real-linear precoding or complex channels with complex-linear (proper) precoding, over any number of symbol extensions. The linear DoF region is $\{d_1,d_2\le1,\ (J_2-1)d_1+J_2d_2\le J_2,\ J_1d_1+(J_1-1)d_2\le J_1\}$, so the linear sum DoF is $(J_1+J_2)/(J_1+J_2-1)$. This value is the WSK conjectured value, and it is reached by an explicit scheme over $J_1+J_2-1$ extensions for every non-degenerate configuration over any infinite field.

The proof uses a Kronecker-independence lemma. One consequence is that at *rational* real channel coefficients, single-layer rational-dimension (real interference alignment) schemes cannot exceed the same value. The generic real DoF are $4/3$ for $J_1,J_2\ge2$ and $3/2$ for $J_1=1,J_2\ge2$. I reduce the information-theoretic DoF at rational channels to a dependent sum–difference entropy inequality (conjectural, with numerical support). The attempt also corrects an overclaim in `2026-12-12-gemini.md`. The finite-SNR central target (exact region for $J_1=J_2=2$) is not advanced here.

## Approach

The prior attempts (`2026-12-12-codex-new-r1-e.md`, `2026-12-12-gemini.md`) target the finite-SNR region for $J_1=J_2=2$ by constant-gap rate splitting. I first read the primary DoF sources (Gou–Jafar–Wang arXiv:0909.4177 and the abstract of Maddah-Ali arXiv:0909.5006) to see what remains open at the DoF level after "almost surely" alignment results. Two things are not covered there.

1. GJW achieve the $4/3$ values by *breaking* the Kronecker structure $I_T\otimes h$ of symbol-extended constant channels. They use asymmetric complex signalling (complex case) or lattice scaling by irrational channel coefficients (real case). GJW remark that symmetric linear alignment fails for their particular construction (their Appendix B remark), but they give no general converse for linear schemes.
2. The real-setting results hold only for generic (algebraically independent) coefficients. At rational coefficients the rational-dimension framework collapses to linear algebra over $\mathbb Q$ with Kronecker structure, as in the Etkin–Ordentlich phenomenon for interference channels.

So the natural tractable theorem is a converse for all Kronecker-linear schemes. The information-theoretic version at rational channels then becomes an additive-combinatorics question.

## Claims

1. **[proved]** *(Kronecker independence lemma.)* Let $F$ be any field, $V\subseteq F^T\otimes F^2$ a subspace, $a\in F^{1\times2}$ a nonzero row with $I_T\otimes a$ injective on $V$. Let $b_1,\dots,b_J$ be pairwise non-parallel rows, none parallel to $a$. Then
   $$\sum_{k=1}^J \dim\big(V\cap\ker(I_T\otimes b_k)\big)\le\dim V,\qquad\text{equivalently}\qquad \sum_{k=1}^J\operatorname{rank}\big((I_T\otimes b_k)|_V\big)\ge (J-1)\dim V .$$

2. **[proved]** *(Linear DoF region.)* Consider the two-user compound MISO BC with $M=2$ and state rows $\mathcal S_1=\{a_j\}$, $\mathcal S_2=\{b_k\}$ over a field $F$. Use linear schemes over $T$ symbol extensions, with the definition in Details: zero-forcing receivers, where each receiver may also decode any subset of the other user's streams. Assume the $J_2$ rows $b_k$ are pairwise non-parallel and some $a\in\mathcal S_1$ is parallel to no $b_k$. Then every decodable scheme satisfies $J_2 d_2+(J_2-1)d_1\le J_2$, with the symmetric statement as well. Suppose all $J_1+J_2$ rows are pairwise non-parallel and $F$ is infinite. Then the bounds are tight: the linear DoF region is exactly
   $$\mathcal D_{\rm lin}=\{d\ge0:\ d_1\le1,\ d_2\le1,\ (J_2-1)d_1+J_2d_2\le J_2,\ J_1d_1+(J_1-1)d_2\le J_1\},$$
   with sum $(J_1+J_2)/(J_1+J_2-1)$ attained at $T=J_1+J_2-1$ by $J_2$ streams $w_k\otimes b_k^{\perp}$ for user 1 and $J_1$ streams $u_j\otimes a_j^{\perp}$ for user 2, where the $w_k,u_j\in F^T$ are generic.

3. **[proved]** *(The WSK conjectures hold within linear schemes.)* Take $M=2$ and generic states. The best sum DoF of real-linear schemes on real channels, or complex-linear schemes on complex channels, over arbitrary symbol extensions, is $(J_1+J_2)/(J_1+J_2-1)$. This equals $1+1/J$ for $(J_1,J_2)=(1,J)$ (WSK Conjecture 1 with $M=2$, as restated by GJW) and $2J/(2J-1)$ for $J_1=J_2=J$ (WSK Conjecture 2 with $M=2$). The information-theoretic DoF are $3/2$ and $4/3$ (GJW Theorems 1–3, Maddah-Ali). The gap is therefore *exactly* the benefit of non-Kronecker signalling. That means improper/asymmetric complex signalling, which is real-linear but not complex-linear, for complex channels, and irrational lattice scaling for real channels.

4. **[proved]** *(Rational real channels: single-layer real interference alignment collapses.)* Let all state rows be rational. Take any single-layer rational-dimension alignment scheme (definition in Details, the accounting used by Motahari et al. and by GJW's real-setting schemes). It satisfies $J_2d_2+(J_2-1)d_1\le J_2$ and $J_1d_1+(J_1-1)d_2\le J_1$, so its sum DoF is at most $(J_1+J_2)/(J_1+J_2-1)$. Examples: $4/3<3/2$ for $(J_1,J_2)=(1,3)$, and $6/5<4/3$ for $(3,3)$, whereas generic real channels give $3/2$ and $4/3$. For $(J_1,J_2)\in\{(1,2),(2,2)\}$ there is no loss, since the linear value equals the generic value.

5. **[sketch]+[conjectural]** *(Information-theoretic DoF at rational channels.)* Suppose that for $\mathbb Z^n$-valued jointly distributed $(A,B)$
   $$I(A-B;A+B)\le C\,\delta(A,B),\qquad \delta(A,B):=2H(A)+2H(B)+2H(A+B)-3H(A,B), \tag{S}$$
   holds with an absolute constant $C\ge\tfrac12$ (this is [conjectural]). Take the real instance with user-1 states $(1,0),(0,1),(1,1)$ and user-2 state $(1,-1)$. Then every code satisfies $d_2\le\kappa(1-d_1)$ with $\kappa=2-\tfrac1{3C}<2$, so the sum DoF is $\le 2-1/\kappa<3/2$. This reduction is a [sketch]. Similarly, take the $J_1=J_2=3$ instance $\mathcal S_1=\{(1,0),(0,1),(1,1)\}$, $\mathcal S_2=\{(1,-1),(-2,-4),(-1,-5)\}$. It has sum DoF $\le 2\kappa/(1+\kappa)<4/3$ [sketch], while linear schemes achieve $6/5$ (Claim 2). Without (S), only the trivial bracket $[6/5,4/3]$ is known for that instance.

6. **[heuristic]** *(Evidence for (S).)* A local search over joint pmfs on $\{0,\dots,k-1\}^2$, $k\le9$, found $\sup I(A-B;A+B)/\delta\approx1.59$. For iid uniform pairs the ratio is exactly $1$ for $N\in\{4,16,64\}$. If $C=1.6$, Claim 5 would give sum DoF $\le 1.442$ for the $(3,1)$ instance and $\le 1.283$ for the $(3,3)$ instance.

7. **[proved]** *(Error in `2026-12-12-gemini.md`.)* Its Summary and Dead End 2 assert that Claim 4 shows "why non-Gaussian alignment is unavoidable at $\max(J_1,J_2)\ge3$" and that $J_1=J_2=2$ is "the exact boundary of linear Gaussian constant-gap optimality". For complex channels this is false. GJW Theorem 1 ($J_1=1,J_2=3$, DoF $3/2$) and Theorem 2 ($J_1=J_2=3$, DoF $4/3$) are achieved by *linear* zero-forcing schemes with independent real Gaussian streams, using asymmetric (improper) complex signalling, plus symbol extensions for Theorem 2. These exceed gemini's bound $(J_1+J_2)/(J_1+J_2-1)$, which is $4/3$ and $6/5$ respectively. Gemini's displayed inequality is correct for the class its proof covers: single-letter proper complex or real Gaussian streams. I checked Steps 1–3, and the inequality also holds verbatim for $J_1=1$. The error is the interpretation, not the algebra.

8. **[proved]** *(Catalog status.)* The *DoF* of the finite-state compound MISO BC is settled for generic states: $4/3$ for $J_1,J_2\ge2$ (GJW real setting; Maddah-Ali, both real and complex), and $3/2$ for $J_1=1,J_2\ge2$ (GJW Theorem 3, real; Theorem 1, complex, $J_2=3$). The catalog's actual target is different and remains open in the literature: the finite-SNR region for $J_1=J_2=2$, and a $J$-uniform constant gap. Two unverified repository attempts claim constant-gap characterizations for $J_1=J_2=2$: gap $200+4\log_2\kappa^2$ in codex, and a universal gap of 22 units in gemini. I spot-checked parts of the gemini converse (below) and found no error, but I have not verified those claims end to end. There is no frozen Lean statement (`lean_status: pending`).

## Details

### Claim 1 (proof)

Choose a covector $g$ with $(a,g)$ a basis of $(F^2)^*$, and let $n_k\ne0$ satisfy $b_kn_k=0$. Since $b_k\nparallel a$, $an_k\neq0$. Put $\lambda_k:=gn_k/an_k$. These are pairwise distinct, because $n\mapsto(an:gn)$ is injective on projective points. Let $W_k:=\{w\in F^T: w\otimes n_k\in V\}$. Then $V\cap\ker(I\otimes b_k)=W_k\otimes n_k$, because $\ker(I\otimes b_k)=F^T\otimes n_k$. Define
$$\Phi:\bigoplus_kW_k\to V,\ (w_k)\mapsto\sum_kw_k\otimes n_k,\qquad M:\bigoplus_kW_k\to F^T,\ (w_k)\mapsto\sum_k w_k,\qquad M_\Lambda:(w_k)\mapsto\sum_k\lambda_kw_k .$$
After the bijective rescaling $w'_k=(an_k)w_k$, $(I\otimes a)\Phi=M$ and $(I\otimes g)\Phi=M_\Lambda$. So $\ker\Phi=\ker M\cap\ker M_\Lambda$ (both computed on the rescaled tuples).

Injectivity of $I\otimes a$ on $V\supseteq\operatorname{im}\Phi$ gives $\ker M\subseteq\ker\Phi\subseteq\ker M_\Lambda$. Hence there is a linear $R$ on $S:=\operatorname{im}M$ with $RM=M_\Lambda$. Evaluating on tuples supported in one coordinate gives $Rw=\lambda_kw$ for $w\in W_k$. Eigenspaces of distinct eigenvalues are independent, so $M$ is injective, and then $\ker\Phi\subseteq\ker M=0$. Therefore $\sum_k\dim W_k=\dim\operatorname{im}\Phi\le\dim V$. $\blacksquare$

The bound is tight; the exhaustive checks below attain slack $0$. Without injectivity it fails: $V=W\otimes F^2$ gives $\sum_k=J\dim W>2\dim W$ for $J\ge3$.

### Claim 2 (definitions and proof)

**Scheme.** Streams $v_i\in F^{2T}$, each belonging to message 1 ($i\in S_1$) or 2 ($i\in S_2$). Receiver $r$ (a state row $h_r$) applies $H_r=I_T\otimes h_r$ and chooses a set $D_r$ that contains its own message's streams. Receiver $r$ is *decodable* if $\{H_rv_i\}_{i\in D_r}$ are linearly independent and their span meets $\operatorname{span}\{H_rv_i\}_{i\notin D_r}$ only in $0$. These are exactly the zero-forcing separability conditions, so interference decoding is allowed. The linear DoF are $d_k=|S_k|/T$, and $V_k:=\operatorname{span}\{v_i\}_{i\in S_k}$.

**Converse.** At an $a$ as in the hypothesis, decodability makes $H_a$ injective on $V_1$. At $b_k$, write $V_1=V_1^{(k)}\oplus V_1^{\rm rest}$ (decoded and undecoded user-1 streams). Decodability gives
$$\dim V_2+\dim V_1^{(k)}+\dim H_{b_k}V_1^{\rm rest}\le\dim H_{b_k}(V_1+V_2)\le T,$$
and $\dim H_{b_k}V_1\le\dim V_1^{(k)}+\dim H_{b_k}V_1^{\rm rest}$. So $\dim V_2+\operatorname{rank}(H_{b_k}|_{V_1})\le T$ for every $k$. Summing over $k$ and applying Claim 1 gives $J_2\dim V_2+(J_2-1)\dim V_1\le J_2T$. The symmetric bound uses one $b$ that is injective on $V_2$. Also $\dim V_1\le T$ by injectivity.

The only place $T$ enters is $\dim H_r(V_1+V_2)\le T$. The bound therefore holds with $T$ replaced by $T':=\max_r\dim H_r(V_1+V_2)$, and the ambient space may be $F^n\otimes F^2$ for any $n$; Claim 4 uses this.

**Achievability.** Set $T=J_1+J_2-1$, $V_1=\operatorname{span}\{w_k\otimes b_k^\perp\}_{k\le J_2}$, $V_2=\operatorname{span}\{u_j\otimes a_j^\perp\}_{j\le J_1}$, and decode no interference. At $a_j$: $H_{a_j}(w_k\otimes b_k^\perp)=(a_jb_k^\perp)w_k$ with a nonzero scalar, and $H_{a_j}(u_l\otimes a_l^\perp)=(a_ja_l^\perp)u_l$, which vanishes iff $l=j$. So decodability at $a_j$ is exactly linear independence of the $T$ vectors $\{w_k\}_k\cup\{u_l\}_{l\ne j}$, and symmetrically at $b_k$. Each condition is the non-vanishing of a $T\times T$ determinant polynomial in $(w,u)$, and it is nonzero at a standard-basis assignment. A finite product of nonzero polynomials has a non-root over an infinite field. Region: for $J_1,J_2\ge2$ the vertices are $(0,0),(1,0),(0,1)$ and $(J_2,J_1)/(J_1+J_2-1)$, all achievable (time sharing). For $J_1=1$ the corner is $(1,1/J_2)$. $\blacksquare$

### Claim 3

Use $F=\mathbb R$ (real channels, real-linear schemes) or $F=\mathbb C$ (complex-linear schemes). Generic rows are pairwise non-parallel, so Claim 2 applies. In the real representation of a complex channel, asymmetric complex signalling is real-linear, but the extended channel is the $2T\times4T$ real matrix $I_T\otimes\begin{psmallmatrix}\Re h&-\Im h\\ \Im h&\Re h\end{psmallmatrix}$. That is not of the form $I_{T'}\otimes(\text{row})$ over $\mathbb R$, so Claim 2 does not apply, consistent with GJW Theorems 1–2. GJW quote WSK's linear achievability of $2J/(2J-M+1)=6/5$ at $J=3$ ($T=5$, their description of WSK Theorem 7). Claim 2 shows that $6/5$ is optimal for linear schemes and that the alignment is unnecessary: generic $w,u$ already suffice at $T=5$.

### Claim 4 (rational channels)

**Class.** Real channels. The transmit signal is $X=\lambda\sum_iv_is_i$ with $v_i\in\mathbb R^2$ and integer symbols $|s_i|\le Q$. Receiver $r$ sees the coefficients $c_{r,i}=h_r v_i$. It decodes $D_r\supseteq$ (its own streams) if $\{c_{r,i}\}_{i\in D_r}$ together with a $\mathbb Q$-basis of $\operatorname{span}_{\mathbb Q}\{c_{r,i}\}_{i\notin D_r}$ is $\mathbb Q$-linearly independent (Khintchine–Groshev separability). Let $m_r=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{c_{r,i}\}_i$. With one common constellation, each stream carries $1/\max_rm_r$ DoF, so $d_k=|S_k|/\max_rm_r$. This is the single-layer accounting.

**Proof.** Fix a $\mathbb Q$-basis $\beta_1,\dots,\beta_n$ of $\operatorname{span}_{\mathbb Q}$ of all coordinates of all $v_i$, and write $v_i\leftrightarrow x_i\in\mathbb Q^n\otimes\mathbb Q^2$. For a rational row $h$, $h v_i=\sum_t[(I_n\otimes h)x_i]_t\beta_t$. So the $\mathbb Q$-linear relations among the received coefficients are exactly the linear relations among the vectors $(I_n\otimes h)x_i$. Separability becomes the decodability of Claim 2 over $F=\mathbb Q$, and $m_r=\dim H_r(V_1+V_2)$. By the $T'$ remark in Claim 2, $J_2|S_2|+(J_2-1)|S_1|\le J_2\max_rm_r$. Dividing gives the bound. Comparison values: GJW Theorem 3 gives $3/2$ for real generic $J_1<2\le J_2$, and GJW/Maddah-Ali give $4/3$ for $J_1,J_2\ge2$. $\blacksquare$

This does not cover multi-layer (power-split) lattice schemes. Claim 4 is a statement about a scheme class; the information-theoretic question is Claim 5.

### Claim 5 (reduction, sketch)

Scale the states to integer rows; this costs only $O(1)$ in rate. Let $\bar X=\lfloor X^n\rceil\in\mathbb Z^{2\times n}$. For an integer row $h$, $Y_h-h\bar X$ has bounded variance, so $|I(M;Y_h^n)-I(M;h\bar X^n)|\le nc$. Fano then gives $H(M_1\mid h\bar X)\le nc'$ for user-1 states and the same for user 2. Each coordinate has entropy $\le L:=\tfrac n2\log P+O(n)$.

Write $A=\bar x$, $B=\bar y$, $Z=A+B$, $D=A-B$, and condition on $M_1$. Then $H(A|M_1),H(B|M_1),H(Z|M_1)\le h L+O(n)$ with $h=1-d_1$, because $A$, $B$ and $Z$ each determine $M_1$ up to $nc'$. Also $H(D|M_1)\ge d_2L-O(n)$ (user 2 decodes from $D$), and $j:=H(A,B|M_1)\ge H(D|M_1)$.

Apply (S) to each conditional law, using $H(D)=H(D|Z)+I(D;Z)=j-s+I(D;Z)$ (torsion-free shearing):
$$H(D)\le(1-3C)j+(2C-1)s+2C(a+b).$$
With $C\ge\frac12$, $j\ge H(D)$, $a,b,s\le hL$, this gives $3C\,H(D)\le(6C-1)hL$. So $d_2\le(2-\frac1{3C})(1-d_1)$. For $J_1=J_2=3$, the user-2 states are $u=b_1X$, $v=b_2X$ and $u+v=b_3X$, and $u-v=3(x+y)$ is a user-1 observation. $H(3W)=H(W)$ on $\mathbb Z$ gives the symmetric bound, and $d_1=d_2$ gives $2\kappa/(1+\kappa)$.

In the uniform-set (noiseless) idealization, the corresponding combinatorial statement follows from Balog–Szemerédi–Gowers plus Ruzsa's sum–difference inequality, but with non-explicit polynomial losses. That is why I state (S) explicitly.

## Verification

All code is in `attempts/compound-miso-bc-finite-state/code/claude-opus-5-5-linear-dof/`. It uses Python 3 with numpy/scipy; outputs are saved next to the scripts.

- `linear_dof_check.py` → `linear_dof_check.out.txt` (about 10 s):
  - **(A)** Exact rational-rank verification over $\mathbb Q$ of the Claim 2 scheme at integer rows for $(J_1,J_2)\in\{(1,2),(1,3),(1,5),(2,2),(2,3),(3,3),(3,4),(4,4),(5,7)\}$. Sum DoF equals $(J_1+J_2)/(J_1+J_2-1)$ in every case. This confirms Claims 2 and 4 achievability at rational channels.
  - **(B)** Exhaustive check of Claim 1 over $\mathbb F_3$ ($T=2,3$; 56,632 subspaces at $T=3$) and $\mathbb F_5$ ($T=2$), with all remaining projective directions as the $b_k$. Minimum slack is $0$, with no violation.
  - **(C)** Exhaustive search over all decodable $(V_1,V_2)$ in $\mathbb F_3^{4}$ ($T=2$), all state sets. There are 0 violations of the Claim 2 bounds, and the maxima match the bound wherever $T$ permits integrality.
- `ratio_search.py 9 40 1` → `ratio_search.out.txt`: the heuristic search for Claim 6. This is local search on small supports. It cannot rule out large-scale structures that violate (S).
- `entlp.py`, `lp_sumdiff.py`, `lp_idz.py`, `lp_indep_test.py` → `entropy_lp_deadend.out.txt`: the entropy-LP dead end below. As a sanity check, the same LP machinery reproduces the independent sum–difference bound: it gives $\max H(A-B)=1.5=\max\min(a+b,3s-a-b)$ under $a,b,s\le1$.
- **Gemini audit (by hand).** I checked its Lemma 2, Lemma 3 (A1)–(A5), the genie bounds (G), Lemma 4 (all steps, including the projective triangle inequality for $\delta$) and Bound 3. I found no error. Its Claim 4 Steps 1–3 are correct for single-letter proper Gaussian streams. The error is confined to the interpretation (Claim 7). Its script runs and prints the reported PASS lines; I reran it.

## Dead ends

1. **Entropy-LP proof of (S).** I relaxed (S) to an LP: the Shannon cone, plus torsion-free functional dependencies ($v$ is a function of $S$ iff $v\in\operatorname{span}_{\mathbb Q}S$), plus conditional copies given $A+B$ (the GGMT Balog–Szemerédi–Gowers construction) and independent copies. With up to 12 variables the LP is unbounded for $I(D;Z)/\delta$, and gives only the trivial $H(A-B)\le2$ for the dependent problem.

   The obstruction is precise. Near the extremal point $I(A;B)\approx0$, the argument needs "$(A',B)$ is distributed like $(A,B)$" for an independent copy $A'$. That is a distributional identity, not an entropic one, and it is only approximately true when $I$ is small. Marginal Ruzsa distances are genuinely not controlled by $\delta$. Mixing a point mass with weight $p$ gives $\delta=3h(p)$ but $d[A;-B]\approx p(1-p)\log N$. So any proof must work conditionally on $A+B$, as BSG does, and then glue the fibres. Plain Ruzsa or Plünnecke chains on marginals cannot work.
2. **The improved Ruzsa triangle (GGMT Lemma 3.17) with an independent pivot** gives $H(A-B)\le\frac{a+b}2+d[A;V]+d[V;B]$. It fails for the same reason: it needs marginal distances.
3. **Direct finite-SNR attempt (priority 1).** I did not find a route beyond the two prior attempts' constant-gap arguments. The exact region for $J_1=J_2=2$ would need an extremal inequality handling two non-degraded pairs simultaneously (see gemini Dead End 1). I recorded no new progress there.

## Novelty check

- I read the full text of GJW arXiv:0909.4177 v1, extracted locally. It covers WSK's conjectures and linear achievability, Theorems 1–3, the Appendix B remark on symmetric signalling failing for their construction, and Examples 1–4 (linear alignment for compound MIMO). It contains no general converse for linear schemes and no treatment of rational coefficients.
- I read only the abstract of Maddah-Ali arXiv:0909.5006 v3. It states that $MK/(M+K-1)$ is achievable for any $J_r$ and optimal when $J_r\ge M$. It mentions no linear converse.
- I read GGMT arXiv:2311.05762 (entropic BSG, Lemma A.2 and Lemma 3.17) for the tools.
- I could not access the WSK ITA 2007 paper itself. WSK may contain a linear-scheme converse for special cases, such as $J=M$, where they prove optimality information-theoretically. A web search for later linear-DoF results was attempted, but the search tool was rate-limited this session.
- Novelty of Claims 1–4 is therefore *plausible but unconfirmed*. The Kronecker lemma is elementary and may be folklore in the "constant MIMO channel / symbol extension" literature; a targeted search should cover Bresler–Cartwright–Tse feasibility work and Wang–Gou–Jafar subspace alignment chains.

## References

- Prior attempts: `2026-12-12-codex-new-r1-e.md` (constant gap, gain-ratio dependent; not re-verified), `2026-12-12-gemini.md` (universal gap claim not re-verified; Claim 4 interpretation corrected in Claim 7 above).
- T. Gou, S. A. Jafar, C. Wang, "On the degrees of freedom of finite state compound wireless networks – settling a conjecture by Weingarten et al.," arXiv:0909.4177 (v1, Sep. 2009). Used: Conjectures 1–2 as restated, Theorems 1–3, and the Appendix B remark.
- M. A. Maddah-Ali, "On the degrees of freedom of the compound MIMO broadcast channels with finite states," arXiv:0909.5006 (v3, Oct. 2009); abstract only.
- H. Weingarten, S. Shamai, G. Kramer, "On the compound MIMO broadcast channel," Inf. Theory Appl. Workshop, 2007 (as cited and restated by GJW; not read directly).
- W. T. Gowers, B. Green, F. Manners, T. Tao, "On a conjecture of Marton," arXiv:2311.05762 (Lemma A.2 entropic BSG; improved Ruzsa triangle, PFR blueprint Lemma 3.17).
- R. Etkin, E. Ordentlich, rational-coefficient DoF discontinuity for interference channels; cited for context only, not re-read.
