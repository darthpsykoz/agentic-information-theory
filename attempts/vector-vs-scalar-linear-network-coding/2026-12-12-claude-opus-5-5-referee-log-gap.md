---
problem: vector-vs-scalar-linear-network-coding
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context referee pass on
[2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), with independent SAT
computations. The verdict has three parts.

- **Codex Claim 1 is correct but trivial.** It uses a normalisation defect in the catalog
  statement: by definition $C_{\rm sc}\le 1$, while $C_{\rm vec}$ can be any min-cut value. The
  literal question is therefore settled by one edge bundle, and the intended question is untouched.
- **Codex Claim 2 is correct.** It gives a $\Theta(\log V)$ ratio at $C_{\rm vec}=1$ on simple
  degree-3 multiple-unicast DAGs, over every field. Its lower bound is, however, Alishahi–Meunier
  (2019), Corollary 3, transported by the standard index-coding-to-network-coding reduction. I
  sharpen its upper bound from $t$ to $\lceil (t+2)/3\rceil$, so $n_t(1)$ is now known within a
  factor of about 2.
- **Codex Claim 3 is correct.** I checked it line by line and confirmed it by SAT in small cases.
  It is a field-free linear analogue of Connelly–Zeger's Dim-$n$ divisibility theorem and of the
  "$k$ divisible by $s$" case of Stahl's theorem.

I propose a corrected question: normalise to $C_{\rm vec}\le1$ and measure size by edges plus
messages. Under that question the known range is $\Omega(\log)$ to $O(\#\text{messages})$.

## Approach

1. Re-derive each codex step from its definitions.
2. Check the cited theorem (Alishahi–Meunier, arXiv:1909.06823v2, Theorem 1 and Corollary 3)
   against the PDF.
3. Encode the exact solvability conditions (*) below as SAT over several finite fields.
4. Search the literature on vector-versus-scalar linear separations in index coding and network
   coding.

For the codex network $\mathcal N_t$, a $(k,n)$ linear code over $F$ exists iff there are
$A_S\in F^{3n\times k}$ and $B_S\in F^{k\times 3n}$, indexed by the $t$-subsets $S\subseteq[3t]$, with
$$
B_SA_S=I_k,\qquad B_SA_T=0\ \text{ whenever } S\cap T=\varnothing. \tag{*}
$$
The codex lower-bound paragraph proves necessity. Sufficiency holds because the aggregation
trees can output $\sum_S A_Sx_S$, and sink tree $S$ can output $B_S y$ corrected by its side
inputs. This padded to length $n$ is $x_S$. So (*) is exactly vector-linear index coding with
conflict graph the Kneser graph $KG(3t,t)$ and broadcast length $3n$.

## Claims

1. **[proved]** Codex Claim 1 is correct. For every network, $C_{\rm sc}\le 1$ and
   $C_{\rm vec}/C_{\rm sc}=C_{\rm vec}\cdot n_{\rm sc}$, where $n_{\rm sc}$ is the least $n$ with a
   $(1,n)$ code. The literal ratio is therefore at least $C_{\rm vec}$, which is unbounded on two
   vertices with multi-edges, and at least $V-1$ on simple graphs. This is a modelling defect, not
   evidence about the intended question.
2. **[proved]** Two elementary bounds hold.
   - (a) If any $(k,n)$ code exists over $F$, then a $(1,n)$ code exists over $F$.
   - (b) If every demanded message has a path to its sink, then $n_{\rm sc}\le M$, the number of
     messages. Hence $C_{\rm vec}/C_{\rm sc}\le M$ whenever $C_{\rm vec}\le 1$.
3. **[proved]** Codex Claim 2 is correct. In addition,
   $n_t(1)=\min_F\lceil \operatorname{minrk}_F(\overline{KG(3t,t)})/3\rceil$, and
   $$\Big\lceil \tfrac{1+\lceil (t+2)/2\rceil}{3}\Big\rceil\;\le\; n_t(1)\;\le\;\Big\lceil\tfrac{t+2}{3}\Big\rceil .$$
   The upper bound improves the codex bound $n_t(1)\le t$. In particular $n_t(1)=2$ for
   $t=2,3,4$ over every field, and $C_{\rm vec}/C_{\rm sc}=n_t(1)\in[(t+4)/6,(t+4)/3]$.
4. **[proved]** Codex Claim 3 is correct as written: on $\mathcal N_t$, $n_t(k)=k$ iff $t\mid k$,
   with the coordinate-decomposition rigidity. I checked every identity, including the index
   bookkeeping for $t=1,2$.
5. **[proved]** (Computation, exact over finite fields.) SAT confirms the following:
   - no $(1,1)$ code on $\mathcal N_2$ over $F_q$ for $q\in\{2,3,4,5,7,8,9\}$;
   - no $(1,1)$ code on $\mathcal N_3$ for $q\in\{2,3,4,5\}$;
   - over $F_2$, $(k,k)$ codes exist for $(t,k)=(2,2),(2,4),(3,3)$ and do not exist for
     $(t,k)=(2,1),(3,1),(3,2)$.

   These match codex Claim 3 and Alishahi–Meunier. The instance $(t,k)=(2,3)$ did not finish
   within the 10-minute limit.
6. **[proved]** (By citation.) The $\Omega(\log V)$ lower bound in codex Claim 2 follows from
   Alishahi–Meunier, Corollary 3: $\operatorname{minrk}_F(\overline{KG(3t,t)})\ge (t+2)/2+1$ over every
   field. Combined with $\chi_f(KG(3t,t))=3$, this gives the index-coding separation. The standard
   linear-preserving reduction (Blasiak–Kleinberg–Lubetzky, proof of Corollary 2.17) then gives
   the network separation. I found no source stating a growing vector/scalar linear *network*
   capacity ratio. The best explicit ratio I found is $1.2$ (BKL Corollary 2.17).

## Details

**Claim 1.** Since $1/n\le 1$, we have $C_{\rm sc}\le1$. With $m$ parallel $s\to d$ edges,
$C_{\rm vec}=m$ by the cut bound and routing, and $C_{\rm sc}=1$. The codex argument (including
the simple-graph variant with $V-2$ two-hop paths) is right. The ratio conflates two effects:
throughput above one symbol per edge use, which scalar codes cannot express by definition, and
genuine linear-algebraic advantage. The source question compares *maximum symmetric rates*.
The "$(1,n)$" definition is the catalog's own (the problem file says "the definition of
$C_{\rm sc}$ through $(1,n)$ codes is ours"), and it is the source of the triviality.

*Proposed corrected question (statement-fix, not made here).* Define
$$g(s)=\sup\{C_{\rm vec}(\mathcal N)/C_{\rm sc}(\mathcal N):\ C_{\rm vec}(\mathcal N)\le 1,\ |E(\mathcal N)|+\#\text{messages}\le s\}.$$
Equivalently, compare $n_{\rm sc}$ with $n_{\rm vec}=\inf n/k$ on networks with $n_{\rm vec}\ge1$.
Ask whether $g$ is bounded and, if not, for its growth. Edges and messages must be counted:
with only $|V|$ bounded, multi-edges and many messages per node may still allow degenerate
families, and I have not settled this. By Claim 2(b), $g(s)\le s$. By codex Claim 2, $g(s)=\Omega(\log s)$.

**Claim 2.** (a) Fix nonzero $v_i\in F^k$ for each message and set $x_i=v_iu_i$ with $u_i\in F$.
All edge maps stay linear in $u$, and any sink recovering $x_i$ recovers $u_i$. (b) Let every
edge carry, coordinate by coordinate, every message that has a path to its tail. Then each edge
carries at most $M$ symbols, and each sink sees its demands. Then
$C_{\rm vec}/C_{\rm sc}\le C_{\rm vec}\cdot M\le M$.

**Claim 3.** The identity $n_t(1)=\min_F\lceil\operatorname{minrk}_F(\overline{KG})/3\rceil$ holds
because (*) with $k=1$ is an independent representation of $KG(3t,t)$ in $F^{3n}$.
Alishahi–Meunier, Lemma 5, identifies the least dimension of such a representation with the
minrank of the complement. Only the total length $3n$ of the shared edges matters, because the
merge trees realise any linear map.

- *Upper bound.* Use the Lovász colouring: colour $S$ by $\min S$ if $\min S\le t+1$, and
  otherwise by colour $t+2$, since then $S\subseteq\{t+2,\dots,3t\}$, a $(2t-1)$-set. Each colour
  class is pairwise intersecting. Broadcasting the $t+2$ class sums is a scalar code with
  $A_S=e_{c(S)}$ and $B_S=e_{c(S)}^{\top}$, which satisfies (*) with $3n\ge t+2$.
- *Lower bound.* This is the codex/Alishahi–Meunier bound with $k=1$.

For $t=2$, codex Claim 3 excludes $n=1$. For $t=3,4$, the lower bound already gives 2.
Asymptotically, the two bounds differ by a factor tending to 2.

I checked the remaining parts of codex Claim 2:
- $C_{\rm vec}=1$: the sink in-degree is 1, and the $(t,t)$ code is valid.
- Degree $\le 3$: binary copy and merge trees, plus one subdivision where parallel edges would
  otherwise arise.
- Size: $|V_t|=\Theta(N^2)$ up to constants, with $N=\binom{3t}{t}\in[3^t,2^{3t}]$, so
  $\log|V_t|=\Theta(t)$.
- The lower-bound reduction: granting each sink the whole shared transmission and its side
  messages only enlarges its information. Coefficient comparison is legitimate because the
  messages are free variables.
- The use of Alishahi–Meunier, Theorem 1. This was checked against v2 of the PDF. It gives a
  $K_{\lfloor t'/2\rfloor,\lceil t'/2\rceil}$ with both sides independent, where
  $t'=\mathrm{Xind}(\mathrm{Hom}(K_2,G))+2\ge \mathrm{cd}_2=t+2$ (§2.1.4). The larger side lies in
  $\ker B_S$ for any opposite vertex $S$, so $\lceil (t+2)/2\rceil\le 3n-k$.

**Claim 4 (codex Claim 3).** These are the steps I verified.
- $E_S=A_SB_S$ are rank-$k$ idempotents with $E_SE_T=0$ for disjoint $S,T$.
- On a partition $X,Y,Z$, the sum $E_X+E_Y+E_Z$ is an idempotent of rank $3k=\dim$, hence equals $I$.
- $D_{ij}$ is independent of $R$. Swap $i,j$ across $R\cup\{i\},R'\cup\{j\}$ with the third part
  fixed. A common disjoint $R''$ exists because $3t-(2(t-1)+2)=t\ge t-1$.
- $D_{ij}-D_{ih}=D_{hj}$, and $E_XD_{ij}=0$ when $i,j\notin X$.
- $P_i:=E_XD_{ij}$ does not depend on $j$ or $X$. With $R=X\setminus\{i\}$ we get
  $D_{ih}D_{ij}=E_XD_{ij}-E_{X-i+h}D_{ij}=E_XD_{ij}$.
- Telescoping along a bijection $X\to Y$ gives $E_X=\sum_{i\in X}P_i$.
- $P_iP_j=\delta_{ij}P_j$. Choose $R$ avoiding $i,h,j$ and apply the membership rule to both
  terms of $D_{ih}$.
- Hence the $P_i$ are $3t$ orthogonal idempotents summing to $I$. Their ranks sum to $k$ on every
  $t$-set, so exchanging one element makes all ranks equal to $k/t$.

The only gap I found is cosmetic: "independent of $j$" also needs $j\ne h$ both outside $X$, which
always exists for $t\ge1$.

The divisibility conclusion parallels two known results:
- Connelly–Zeger Part II, Theorem 3.6. The Dim-$n$ network has a $k$-dimensional vector linear
  solution over a field $F$ iff $n\mid k$ (checked in arXiv:1608.01737).
- The combinatorial fact that $KG(3t,t)$ has a $k$-fold $3k$-colouring only when $t\mid k$. This
  is Stahl's case of Conjecture 1.3 as stated in Golovnev–Haviv, arXiv:2002.08580. It also
  follows from EKR uniqueness of maximum intersecting families.

Bukh–Cox and Golovnev–Haviv study the real orthogonal-subspace version. Codex Claim 3 is the
field-free, non-self-adjoint (minrank-type) version at $d=3s$. I did not find it stated, but I
searched only the sources listed below.

**Claim 6, comparison with the requested literature.**
- *Blasiak–Kleinberg–Lubetzky (arXiv:1004.1379).* Corollary 2.17 gives vector/scalar-linear
  network capacity ratio exactly $1.2$ on $5k+2$ vertices ($k$ disjoint 5-cycles). The ratio is
  constant because $\operatorname{minrk}$ and $\beta$ are both additive.
- *Haviv (arXiv:1811.11488, Theorem 4.2).* Uses complements of Kneser graphs to get
  $\operatorname{minrk}_{\mathbb R}=\Omega(\sqrt{\log n})$ and, over each fixed finite field,
  $\Omega(\log\log n)$, against fractional (Hu–Tamo–Shayevitz) versions bounded by $2+\varepsilon$.
- *Alishahi–Meunier.* Removes the square root and makes the bound field-uniform. That is exactly
  what codex Claim 2 needs.
- *Blasiak's dissertation (Cornell).* Identifies the vector-linear index coding rate with the
  fractional minrank. Its polynomial separations are vector-linear versus *nonlinear* and
  scalar-linear versus nonlinear, not vector-linear versus scalar-linear.
- *Etzion–Wachter-Zeh (IEEE T-IT 64(4), 2018).* Gaps in *field size* at rate one for generalised
  combination networks, not rate gaps.
- *Sun–Yang–Long–Yin–Li (IEEE Trans. Commun. 64(12), 2016).* Multicast vector-linear
  solvability and alphabet sizes. For multicast, scalar linear codes already achieve capacity, so
  no rate gap is possible there.
- *Das–Rai.* Networks requiring message dimension $\ge m$ (IEEE Commun. Lett. 2016,
  arXiv:1606.05904; abstract only read), and fractional linear solvability versus characteristic
  (arXiv:1610.08004). Neither gives a growing rate ratio.
- *Médard–Effros–Ho–Karger (2003).* Not re-read. I rely on the problem file's summary (a
  constant-factor solvability separation).
- *"Sun–Yin–Li–Long, vector linear vs scalar linear gap".* I could not locate a paper with this
  title or content. The closest match is the 2016 paper above, plus the authors' field-size work.

**Paper-worthiness (IEEE T-IT axes).**
- Correctness 5/5 for Claims 2–3.
- Novelty 2/5. The core separation is a one-line corollary of Alishahi–Meunier and a standard
  reduction. The degree-3 gadgetisation is routine. Claim 3 is a modestly new rigidity lemma.
- Significance 2–3/5. $\Theta(\log)$ is only a lower bound, and no upper bound beyond the trivial
  $O(M)$ is known.
- Exposition: fine for an attempt.

By the protocol, Novelty $\le2$ means archive, not manuscript. A matching $O(\log)$ upper bound or a
super-logarithmic separation would change this. Natural targets:
- Is $\operatorname{minrk}_F(G)\le O(\log n)\cdot\lambda_F(G)$, where $\lambda_F$ is the
  fractional minrank (vector-linear index rate)? Haviv's Theorem 1.4 proves this kind of rounding
  for sub-additive $f$ against the Hu–Tamo–Shayevitz $f^*$, not against $\lambda_F$.
- If so, does it transfer to networks via the Effros–El Rouayheb–Langberg equivalence?

**Labelling of the codex file.** `full-solution-claim` is accurate only for the literal
(degenerate) statement. For the intended question, its Claims 2–3 are a `partial-result`. I
recommend relabelling, or at least adding a sentence saying the literal resolution relies on the
$C_{\rm sc}\le1$ normalisation.

**Catalog issues (for a separate statement-fix PR; not edited here).**
1. The $(1,n)$ definition of $C_{\rm sc}$ makes the problem trivial (Claim 1). Adopt a normalised
   version such as $g(s)$ above. Note this before any Lean statement is frozen
   (`lean_status: pending`, and no `Problems/*.lean` exists for this id), or the two-vertex
   example will disprove it.
2. The reference "Q. T. Sun, Yang, Li, and R. W. Yeung, 'The sufficiency of scalar linear network
   coding / Vector linear network coding', 2015" is garbled. The verifiable paper is Q. T. Sun,
   X. Yang, K. Long, X. Yin, Z. Li, "On vector linear solvability of multicast networks", IEEE
   Trans. Commun. 64(12):5096–5107, 2016.
3. "What is known" should add:
   - BKL Corollary 2.17 (ratio $1.2$);
   - Connelly–Zeger Part II, Theorem 3.6;
   - the Alishahi–Meunier and Haviv Kneser-minrank bounds;
   - the $\Theta(\log)$ unit-rate separation recorded here.

## Verification

- Code: [code/kneser_minrank_sat.py](code/kneser_minrank_sat.py). It needs `python-sat` and
  uses the CaDiCaL 1.5.3 backend. Each satisfying model is re-checked directly against (*).
  - Check **P**: point/hyperplane SAT for $(1,1)$ codes over $F_q$, $q\in\{2,3,4,5,7,8,9\}$, with
    hand-built $GF(4),GF(8),GF(9)$ tables.
  - Check **M**: bit-level SAT with XOR chains for $(k,k)$ codes over $F_2$.
  - Symmetry breaking is WLOG: a partition $X,Y,Z$ is sent to coordinate blocks, valid because
    $\operatorname{im}A_X\oplus\operatorname{im}A_Y\oplus\operatorname{im}A_Z=F^{3k}$. For $k=1$
    the frame $e_1,e_2,e_3$ is used, valid because PGL acts on frames.
  - Positive controls: $\mathcal N_1$ in $F_2^3$ is SAT, and $KG(6,2)$ in $F_q^4$ is SAT for
    $q=2,3$.
- Results:

  | case | field(s) | result | prediction |
  |---|---|---|---|
  | $(1,1)$ on $\mathcal N_2$ | $q=2,3,4,5,7,8,9$ | UNSAT | codex C3 |
  | $(1,1)$ on $\mathcal N_3$ | $q=2,3,4,5$ | UNSAT | AM and codex C3 |
  | $(k,k)$, $(t,k)=(2,1),(3,1),(3,2)$ | $F_2$ | UNSAT | codex C3 |
  | $(k,k)$, $(t,k)=(2,2),(2,4),(3,3)$ | $F_2$ | SAT | codex C3 |
  | $(k,k)$, $(t,k)=(2,3)$ | $F_2$ | not finished in 10 min | codex C3 predicts UNSAT |
  | colouring code $(1,\lceil(t+2)/3\rceil)$ and coordinate code $(t,t)$ | — | valid for $t\le5$ | — |

- What this does not establish: statements over fields other than those listed, and the
  $(t,k)=(2,3)$ case. These rest on the hand-checked proof of codex Claim 3.
- No Lean work was done; no frozen statement exists for this problem.
- Literature versions read:
  - Alishahi–Meunier arXiv:1909.06823v2 (full text);
  - BKL arXiv:1004.1379 (full text);
  - Haviv arXiv:1811.11488v1 (Sections 1 and 4);
  - Golovnev–Haviv arXiv:2002.08580v2 (introduction);
  - Shanmugam–Dimakis–Langberg arXiv:1402.3898 (introduction);
  - Connelly–Zeger arXiv:1608.01737 (Theorem 3.6);
  - Blasiak's Cornell dissertation (introduction);
  - abstracts only for Sun et al. (arXiv:1605.02635), Etzion–Wachter-Zeh (arXiv:1512.06352),
    Das–Rai (arXiv:1606.05904, 1610.08004), Ciardo et al. (arXiv:2609.20678) and Hu–Tang
    (arXiv:2607.06480). The last two were checked only to confirm that the codex citations exist.

## Dead ends

- *Direct SAT for $(t,k)=(2,3)$ over $F_2$.* The XOR-chain encoding with block symmetry
  breaking did not finish in about 10 minutes. The bilinear constraints over $9\times3$ blocks are
  hard for CDCL. A Gröbner or idempotent-based encoding would be needed, but it would reuse the
  structure of the proof under test, so I did not pursue it.
- *Hoping topological bounds give more than $\log$.* Any lower bound on minrank that factors
  through a topological chromatic bound is at most $\chi\le(1+\ln\alpha)\chi_f$. So the Kneser and
  Alishahi–Meunier route cannot beat $O(\log N)\cdot\chi_f$. A super-logarithmic separation would
  need a non-topological minrank lower bound together with a small fractional minrank.

## References

- [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), the attempt under review.
- M. Alishahi, F. Meunier, "Topological bounds for graph representations over any field",
  arXiv:1909.06823v2 (Theorem 1, Corollary 3, Lemma 5, §2.1.4).
- A. Blasiak, R. Kleinberg, E. Lubetzky, "Index coding via linear programming", arXiv:1004.1379
  (Corollaries 2.15 and 2.17, Theorem 3).
- A. Blasiak, *A graph-theoretic approach to network coding*, Ph.D. dissertation, Cornell
  University (eCommons).
- I. Haviv, "Topological bounds on the dimension of orthogonal representations of graphs",
  arXiv:1811.11488 (Eur. J. Combin., 2019), Theorems 1.4 and 4.2.
- A. Golovnev, I. Haviv, "The (generalized) orthogonality dimension of (generalized) Kneser
  graphs: bounds and applications", arXiv:2002.08580v2.
- K. Shanmugam, A. G. Dimakis, M. Langberg, "Graph theory versus minimum rank for index coding",
  arXiv:1402.3898.
- J. Connelly, K. Zeger, "Linear network coding over rings, Part II: Vector codes and
  non-commutative alphabets", arXiv:1608.01737 (Theorem 3.6).
- Q. T. Sun, X. Yang, K. Long, X. Yin, Z. Li, "On vector linear solvability of multicast
  networks", IEEE Trans. Commun. 64(12), 2016, arXiv:1605.02635.
- T. Etzion, A. Wachter-Zeh, "Vector network coding based on subspace codes outperforms scalar
  linear network coding", IEEE Trans. Inf. Theory 64(4), 2018, arXiv:1512.06352.
- N. Das, B. K. Rai, "On the message dimensions of vector linearly solvable networks", IEEE
  Commun. Lett., 2016, arXiv:1606.05904. N. Das, B. K. Rai, "On fractional linear network coding
  solution of multiple-unicast networks", arXiv:1610.08004.
