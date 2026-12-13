---
problem: pir-code-redundancy-constant
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I checked the $\sqrt6$ upper bound of `2026-12-12-codex-new-r1-e.md` independently, by hand and with an end-to-end computer check. I found no error, so $\sqrt2\le\liminf r_{\mathrm{PIR}}(s,5)/\sqrt s\le\limsup\le\sqrt6$.

On the lower-bound side I extend the Rao–Vardy square-span argument to five servers. Every bit contributes a 2-dimensional subspace $K_i$ to the kernel of the evaluation map. Hence $\binom r2=s+\dim\ker\ge s+\dim\sum_iK_i$, and the $\sqrt6$ construction is exactly the case where this sum is almost direct. I also prove that at most $r$ bits can share a "4-sum vector", so the $K_i$ cannot all collapse onto one factor.

I could not turn this into a constant above $\sqrt2$. The obstruction is stated precisely below. I also reduce the most natural route to $\alpha_5=\sqrt2$, adding $o(\sqrt s)$ parities to the optimal 3-server graph code, to a clean per-vertex factorization problem (P). I give exact minima of (P) for $n\le6$ (see the n = 7 note under Verification).

## Approach

1. Literature check of the current bracket (Rao–Vardy 2016/17; Kurz–Yaakobi, DCC 2021).
2. Independent verification of the only better-than-$\sqrt{12}$ upper bound in the repository (codex Claim 1).
3. Extend the Rao–Vardy argument. Their proof uses three recoveries to put every $a_i$ in the span of products of parity columns. Five recoveries give, for each bit, several *different* product representations of $a_i$. Their differences are kernel elements, and a large kernel would raise the constant.
4. Test whether $\alpha_5=\sqrt2$ is plausible. Start from the optimal $k=3$ complete-graph code (redundancy $\approx\sqrt{2s}$). Ask whether $h=o(\sqrt s)$ extra parities can supply the 4th and 5th recoveries while the singleton and both star recoveries are kept. This is the open end of codex Claim 3.

## Claims

1. **[proved]** (Status of the problem.) The best published bounds for $k=5$ are $r_{\mathrm{PIR}}(s,5)\ge\lceil\sqrt{2s+1/4}+1/2\rceil+2$ (Rao–Vardy Thm 3 + puncturing; Kurz–Yaakobi eq. (5)) and the explicit $\sqrt{12s}(1+o(1))$ from four-point packings. The unpublished repository bound $\sqrt{6s}+O(s^{1/4})$ (codex Claim 1) checks out (Claim 2). So $\alpha_5$, if it exists, lies in $[\sqrt2,\sqrt6]$. Neither existence of the limit nor its value is settled in the sources checked.
2. **[proved]** The lifted-ternary-line code of `2026-12-12-codex-new-r1-e.md`, Claim 1, is a 5-server PIR code of redundancy $qm+1$ for every $s\le q(q-1)m^2/6$ ($q=3^d$, $m$ odd), and $\limsup_s r_{\mathrm{PIR}}(s,5)/\sqrt s\le\sqrt6$. I re-derived both the bipartiteness argument and the fifth-recovery coefficient count. The code was also checked by computer (see Verification).
3. **[proved]** (Kernel identity.) Let $G$ be *any* (not necessarily systematic) binary $s\times(s+r)$ matrix with property $P_5$. Normalize it as in Rao–Vardy to $G'=AG=[I_s\mid P]$, with parity columns $x'_{s+1},\dots,x'_{s+r}\in\mathbb F_2^s$. Let $\mathcal E:\Lambda^2\mathbb F_2^r\to\mathbb F_2^s$ send $\sum_{j<k}c_{jk}\,e_j\wedge e_k\mapsto\sum c_{jk}\,x'_{s+j}x'_{s+k}$ (coordinatewise products). Then $\mathcal E$ is onto, and for every $i\in[s]$ there is a subspace $K_i\subseteq\ker\mathcal E$ with $\dim K_i=2$, of the form $K_i=\tau_i\wedge U_i$ ($\tau_i\in\mathbb F_2^r$, $\dim U_i=2$). Consequently
$$\binom r2 = s+\dim\ker\mathcal E\ \ge\ s+\dim\Big(\sum_{i=1}^sK_i\Big).$$
In particular, if $\dim\sum_iK_i\ge c\,s(1-o(1))$ for all 5-PIR matrices, then $\alpha_5\ge\sqrt{2(1+c)}$. With $c=2$ this would give $\alpha_5=\sqrt6$.
4. **[proved]** (Bits sharing a 4-sum.) In Claim 3, $\tau_i$ is the indicator of $T_{i,1}\cup\dots\cup T_{i,4}$, the parity columns of four of the five recoveries of bit $i$. For every $\tau\in\mathbb F_2^r$, $\#\{i:\tau_i=\tau\}\le r$. Hence the $\tau_i$ take at least $s/r$ distinct values, and $\sum_iK_i$ can never sit inside a single $\tau\wedge\mathbb F_2^r$. That single-factor collapse is exactly what happens for $k=4$, where all $K_i\subseteq \mathbf 1\wedge\mathbb F_2^r$.
5. **[proved]** (Reduction for star-retaining extensions.) Take data bits on the edges of $K_m$, the $m$ vertex-star parities, and $h$ further arbitrary parities. Suppose every bit $uv$ uses its singleton and its two star recoveries $p_u+\{x_{uw}\}_{w\ne v}$ and $p_v+\{x_{vw}\}_{w\ne u}$ among its five. Then the following problem (P) is solvable with $n=m-1$ and the same $h$:

   > **(P)** points $x_e\in\mathbb F_2^h$ for the edges $e$ of $K_n$, and for every vertex $y$ two vectors $\lambda_y,\mu_y\in\mathbb F_2^h$ with disjoint supports, such that $(\lambda_y\cdot x_e)(\mu_y\cdot x_e)=[y\in e]$ for all $y,e$.

   Equivalently, the incidence matrix $B$ of $K_n$ factors as a Hadamard product $L\circ M$ with $[L;M]$ of rank $\le h$ through a common point set. Writing $h_P(n)$ for the least feasible $h$, we have $\sqrt{2(n-1)}\lesssim h_P(n)\le n+1$. The lower bound is the codex Claim 3 count; the upper bound uses $\lambda_y=e_0$, $\mu_y=e_y$, $x_{vw}=e_0+e_v+e_w$.
6. **[proved]** (Exact small values, by exhaustive SAT.) $h_P(n)=2,3,4,4,5$ for $n=2,3,4,5,6$. The first case with $h_P(n)<n$ is $n=5$.
7. **[heuristic]** The small values do not separate $h_P(n)=\Theta(\sqrt n)$ from $\Theta(n)$. If $h_P(n)=\Omega(n)$, then no star-retaining extension of the complete-graph 3-PIR code beats $(1+c)\sqrt{2s}$, and the route to $\alpha_5=\sqrt2$ must abandon the star recoveries. If $h_P(n)=o(n)$, the per-vertex obstruction does not rule out $\alpha_5=\sqrt2$.

## Details

**Claim 1.** Rao–Vardy (arXiv:1605.01869v2) prove $r(r-1)\ge2s$ for $k=3$ (Theorem 3). They extend it to all $k\ge3$ only through monotonicity $\rho(s,k+1)\ge\rho(s,k)$, so their constant for $k=5$ is $\sqrt2$. Kurz–Yaakobi (arXiv:2001.03433, *Des. Codes Cryptogr.* 2021, eq. (5)) add the puncturing step $P(s,k)\ge P(s,k-1)+1$ and obtain $P(s,k)\ge s+\lceil\sqrt{2s+1/4}+1/2\rceil+k-3$. That is an additive gain only. Kurz–Yaakobi also show that systematic generator matrices do *not* always attain $P(s,k)$ ($P(6,8)=19$). So any lower-bound argument must handle non-systematic $G$, as Claim 3 does.

**Claim 2.** The construction, notation and recovery sets are those of the codex file.
- *Bipartiteness.* Fix the target $T$ with projected line $b+D$. Let $U\ne T$ meet $T$ in the vertex $(t,a_t)$; it meets $T$ in exactly one vertex, because pairs determine triples.
  - If $U$ projects to a different line with remaining points $y_1,y_2$, then $t+y_1+y_2=0$ and $3b=0$ give $(y_1-b)+(y_2-b)=-(t-b)\in D$. So the two classes in $\mathbb F_3^d/D$ are opposite. They are nonzero, since otherwise the line of $U$ would be $b+D$.
  - If $U$ projects onto $b+D$, then $a_t+a_1+a_2\equiv0\equiv a_t+a_{y_1}+a_{y_2}\pmod m$. So the differences $a_1-a_{y_1}$ and $a_2-a_{y_2}$ are opposite. They are nonzero, since otherwise $|U\cap T|\ge2$.
  - Odd $m$ makes $x\ne-x$ for $x\ne0$, and the classes are nonzero in $\mathbb F_3^d/D$ (characteristic 3). Choosing one class from each opposite pair therefore gives a colour class $C$ with exactly one endpoint of every edge.
- *Fifth recovery.* The coefficient of $x_U$ in $g+\sum_{w\in C}p_w+\sum_{U\cap T=\varnothing,\ |U\cap C|\text{ even}}x_U$ is $1+|U\cap C|+[U\cap T=\varnothing,\ |U\cap C|\text{ even}]$. This is $1$ for $U=T$ (since $C\cap T=\varnothing$), $1+1=0$ when $|U\cap T|=1$, and $0$ when $U\cap T=\varnothing$.
- *Disjointness.* Recoveries 2–4 use only $p_w$ ($w\in T$) and $x_U$ with $U\cap T\neq\varnothing$.
- *Asymptotics.* Truncation to any $s$ kept triples preserves everything, because a subgraph of a bipartite graph keeps the colouring. The choice $s^{1/4}\le q<3s^{1/4}$ with $m$ the least odd integer $\ge\sqrt{6s/(q(q-1))}$ gives $qm+1\le\sqrt{6s}\sqrt{q/(q-1)}+2q+1=\sqrt{6s}+O(s^{1/4})$.

**Claim 3.** I follow Rao–Vardy's normalization. $G$ has full row rank $s$. Some $s$ columns are independent, so $G'=AG=[I_s\mid P]$ with $A$ invertible. The columns $a_i$ of $A$ form a basis of $\mathbb F_2^s$. Let row $l$ of $P$ be $u_l\in\mathbb F_2^r$, and for $t\in\mathbb F_2^r$ write $t\cdot u$ for the vector $(t\cdot u_l)_{l\in[s]}$.

A recovery set $R$ for $e_i$ in $G$ becomes a set with $\sum_{j\in R}x'_j=a_i$. Splitting $R=S\sqcup T$ into systematic and parity parts, with indicator $t$ of $T$, gives
$$t\cdot u = a_i+\mathbf 1_S .$$

At most one of the five recoveries has $T=\varnothing$: two such recoveries would give $a_i=\mathbf 1_{S}=\mathbf 1_{S'}$ with $S\cap S'=\varnothing$, so $a_i=0$. Label four recoveries with nonempty parity parts as $\alpha=1,\dots,4$, with indicators $t_1,\dots,t_4$; they have pairwise disjoint supports.

For any partition $\{1,2,3,4\}=\{\alpha,\beta\}\sqcup\{\gamma,\delta\}$, the supports of $t_\alpha+t_\beta$ and $t_\gamma+t_\delta$ are disjoint. So $(t_\alpha+t_\beta)\wedge(t_\gamma+t_\delta)$ is the squarefree quadratic $\sum_{j\in T_\alpha\cup T_\beta,\,k\in T_\gamma\cup T_\delta}x_jx_k$. Its image under $\mathcal E$ is
$$\big((t_\alpha+t_\beta)\cdot u\big)\big((t_\gamma+t_\delta)\cdot u\big)=(\mathbf 1_{S_\alpha}+\mathbf 1_{S_\beta})(\mathbf 1_{S_\gamma}+\mathbf 1_{S_\delta})=0,$$
because the $S$'s are disjoint. So all three such forms lie in $\ker\mathcal E$.

These three forms sum to $0$, since each cross pair $t_\alpha\wedge t_\beta$ appears twice. Any two of them are distinct, because a monomial $x_jx_k$ with $j\in T_1$, $k\in T_3$ lies in $t_{12}\wedge t_{34}$ but not in $t_{13}\wedge t_{24}$, and similarly for the other pairs. So they span a 2-dimensional $K_i$.

Put $\tau_i=t_1+t_2+t_3+t_4$. Then $t_{34}\wedge t_{12}=\tau_i\wedge t_{12}$ (as $t_{12}\wedge t_{12}=0$), so $K_i=\tau_i\wedge\langle t_{12},t_{13}\rangle$.

Surjectivity of $\mathcal E$ is Rao–Vardy's conclusion $a_i\in\langle X^2\rangle$ for all $i$, which uses three of the recoveries. Rank–nullity then gives $\binom r2=s+\dim\ker\mathcal E$.

*Calibration.* In the $\sqrt6$ construction $\binom r2\approx3s$, so $\dim\ker\approx2s$: the sum $\sum K_i$ is as large as it can be, up to lower order. In the optimal $k=4$ code (graph code plus a global parity) every $\tau_i=\mathbf 1$. There $\sum_iK_i\subseteq\mathbf 1\wedge\mathbb F_2^r$ has dimension $<r$, and the kernel bound gives nothing, consistent with $\alpha_4=\sqrt2$.

**Claim 4.** We have $\tau_i\cdot u=\sum_{\alpha\le4}(a_i+\mathbf 1_{S_\alpha})=\mathbf 1_{W_i}$, where $W_i=S_1\sqcup\dots\sqcup S_4$. So bits with the same $\tau$ have the same $W=W_\tau$. Fix such a bit $i$.

For $l\notin W$ we have $l\notin S_1$, so $a_i(l)=(t_1\cdot u)(l)$. Hence $a_i|_{W^c}\in V_\tau|_{W^c}$, where $V_\tau=\{t\cdot u:\operatorname{supp}t\subseteq\operatorname{supp}\tau\}$ has dimension $\le|\tau|$.

The fifth recovery $(S_5,T_5)$ satisfies $S_5\cap W=\varnothing$ and $T_5\cap\operatorname{supp}\tau=\varnothing$. So for $l\in W$, $a_i(l)=(t_5\cdot u)(l)$, i.e. $a_i|_W\in V_{\bar\tau}|_W$ with $\dim\le r-|\tau|$. This also holds when $T_5=\varnothing$, where $a_i|_W=0$.

The restriction $a\mapsto(a|_{W^c},a|_W)$ is injective, and the $a_i$ are linearly independent. So at most $|\tau|+(r-|\tau|)=r$ bits share $\tau$.

**Claim 5.** Fix the bit $uv$. Recoveries 1–3 use $x_{uv}$, $p_u$, $p_v$ and every edge at $u$ or $v$. So recoveries 4 and 5 use disjoint sets $A,B$ of extra parities, disjoint sets $P_4,P_5$ of stars $p_w$ ($w\ne u,v$), and disjoint sets $E_4,E_5$ of edges of $K_m-u-v$.

Let $\varphi=\sum_{j\in A}z_j$, viewed as a function on edges. Equating coefficients in $\varphi+\sum_{w\in P_4}p_w+\sum_{e\in E_4}x_e=x_{uv}$ gives three conditions:
- $\varphi(uv)=1$;
- $\varphi(uw)=\varphi(vw)=[w\in P_4]$;
- $[ww'\in E_4]=\varphi(ww')+\varphi(uw)+\varphi(uw')$.

Now fix $u$. For distinct $w,w'\ne u$ put $N_j(w,w')=z_j(uw)+z_j(ww')+z_j(uw')$ and $x_{ww'}=(N_j(w,w'))_{j\le h}$. Then:
- $\mathbf 1_A\cdot x_{vw}=\varphi(uv)+\varphi(vw)+\varphi(uw)=1$ for every $w$, and likewise for $B$;
- for $v\notin\{w,w'\}$, $(\mathbf 1_A\cdot x_{ww'})(\mathbf 1_B\cdot x_{ww'})=[ww'\in E_4][ww'\in E_5]=0$.

This is (P) on $V\setminus\{u\}$ with $\lambda_v=\mathbf 1_A$, $\mu_v=\mathbf 1_B$. A global parity copy is the coordinate $z\equiv1$, which gives $N\equiv1$, so (P) covers it too. The upper bound $n+1$ is checked directly. The lower bound: the functions $[y\in e]$, $y\in V'$, span an $(n-1)$-dimensional space, and each is a quadratic polynomial in $x_e$, so $\binom{h}{2}+h+1\ge n-1$.

**Claim 6.** See `claude-opus-5-5-star-core/psat.py`. It encodes (P) directly, with Tseitin AND/XOR chains and the disjoint-support clauses, and runs CaDiCaL 1.5.3 through python-sat. Every SAT answer is re-checked by an independent evaluator (`check`).

Output (least $h$ with a solution; the witnesses are printed by the script):

| $n$ | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| $h_P(n)$ | 2 | 3 | 4 | 4 | 5 |

The witness for $n=5$ is $\lambda=(0110,0011,0010,0101,0100)$, $\mu=(0001,1100,1001,1000,1010)$. It varies $\lambda_y$, which is necessary: if all $\lambda_y$ coincide, the vectors $(\mu_y\cdot x_e)_y$ must contain every weight-2 vector of $\mathbb F_2^n$, which forces $h\ge n$.

## Verification

- `claude-opus-5-5-star-core/verify_lifted_lines.py` builds the actual generator matrix of the codex code as linear forms over the data bits. For every data bit it builds the five recovery sets with the *explicit* colour rule (canonical coset and difference representatives, not a search), XORs each set, and asserts both the result $=x_T$ and pairwise disjointness.
  - Parameters: $(d,m)\in\{(1,1),(1,3),(1,5),(2,1),(2,3),(3,1),(2,5)\}$, full designs ($s$ up to $300$, redundancy up to $46$), plus three random sub-designs each (seed `20261212`). All pass.
  - A mutant colour rule (all vertices off $T$) is caught. This certifies the finite instances, not the asymptotic statement; the latter rests on the proof in Claim 2.
- Claims 3–4 were checked by hand against the definitions. In particular, the three forms of $K_i$ are well defined as squarefree quadratics only because the $T_\alpha$ are disjoint, and that disjointness was checked.
- Claim 6: `python psat.py 2 6` (python-sat 1.8.dev, CaDiCaL 1.5.3), a few seconds per $n$. UNSAT answers rely on the correctness of the encoding, which is short and given in full. A run for $n=7$ did not finish in my time budget, so $h_P(7)\in\{5,6,7,8\}$ remains open here; it is $\ge 5$ by monotonicity in $n$.
- No Lean: the catalog entry has `lean_status: pending` and there is no frozen statement. The verified items are either asymptotic (Claim 2) or structural over all $s$ (Claims 3–5).

## Dead ends

- **Abstract linear algebra on $\sum_iK_i$.** Claim 3 reduces $\alpha_5>\sqrt2$ to a linear lower bound on $\dim\sum_iK_i$. Claim 4 rules out the total collapse seen for $k=4$. But with only "$\ge s/r$ distinct $\tau$'s", the subspaces $\tau\wedge Y_\tau$ can still all lie in $\Lambda^2W$ for a $W$ of dimension $O(\log r)$, so the dimension bound obtainable this way is only polylogarithmic. To go further one must use how the evaluation map acts on the $u_l$, not just the shape $\tau_i\wedge U_i$. I did not find how.
- **Weight-2 per-vertex labels.** In (P), take every $\lambda_y,\mu_y$ to be a single coordinate, so each $y$ gets a pair $\{a_y,b_y\}$, with $x_{vw}=e_{a_v}+e_{b_v}+e_{a_w}+e_{b_w}$. This forces the pair graph on $[h]$ to be triangle-free and $P_4$-free, hence a union of stars, so $h\ge n$. Cut-type parities (block functions on a vertex partition) fail for the same reason: they force $\varphi\equiv1$ inside the target's class, so $\rho_4=\rho_5=1$ on its internal edges.
- **Grid/tensor labelings.** These meet the per-star constraint $L\circ M=I$ with rank $\sim\sqrt n$, but globally they create "cross" edges $\{(p,q'),(p',q)\}$ on which both products are 1. Removing them needs about $n$ correction functions.
- **Two global parities with cut-type extras.** Use $g_1=g_2=$ the global parity, plus extras $z_j(ww')=\ell_j(\lambda(w))+\ell_j(\lambda(w'))$ built from vertex labels. Each extra recovery must contain a constant: without one, $\varphi(uv)=1$ contradicts $\varphi(uw)=\varphi(vw)$. Then $\varphi=1+a(w)+a(w')$ gives $\rho_4\equiv\rho_5\equiv1$ on every edge away from $u,v$, so this fails for every vertex labelling.

## References

- `attempts/pir-code-redundancy-constant/2026-12-12-codex-new-r1-e.md`: Claim 1 verified here (Claim 2); Claim 3 there is the $\sqrt{2(n-1)}$ lower bound on $h_P$ used in Claim 5.
- S. Rao and A. Vardy, "Lower bound on the redundancy of PIR codes," arXiv:1605.01869v2, 2017. Read in full: Lemmas 1–2, Theorem 3, and the monotonicity remark.
- S. Kurz and E. Yaakobi, "PIR codes with short block length," *Des. Codes Cryptogr.* 89 (2021), arXiv:2001.03433. Read the arXiv version: eq. (5); systematic vs. non-systematic, $P(6,8)=19$.
- A. Fazeli, A. Vardy and E. Yaakobi, "Codes for distributed PIR with low storage overhead," Proc. IEEE ISIT 2015; even-$k$ relation $\rho(s,2t)=\rho(s,2t-1)+1$ as quoted by Rao–Vardy.
- *Novelty check.* Searches: "PIR codes redundancy lower bound k = 5 sqrt(s) improved constant", and the arXiv listings above. Sources: Rao–Vardy, Kurz–Yaakobi, and the references in the codex attempt (Lin–Rosnes, Vardy–Yaakobi JSAIT 2023, Hollmann–Luhaäär, Boruchovsky et al. 2026).
  - I found no lower-bound constant above $\sqrt2$ for $k=5$.
  - I found no use of the kernel elements $(t_\alpha+t_\beta)\wedge(t_\gamma+t_\delta)$ or the bound of Claim 4.
  - I found no statement of problem (P).
  - I did not read Wootters' unpublished manuscript on disjoint repair groups.
