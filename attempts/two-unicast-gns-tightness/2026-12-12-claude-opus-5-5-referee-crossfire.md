---
problem: two-unicast-gns-tightness
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-12-codex-new-r1-b.md`. Its mathematics is
correct. The catalog question was settled negatively in 2011 by the problem's own source:
Kamath, Tse and Anantharam (KTA) gave a unit-capacity counterexample in the same paper that
introduced the GNS bound, and they never conjectured that the bound is tight. So the catalog
entry is a catalog error. I propose a sharper replacement question, the feasibility of the rate
pair (1,2), which the 2018 journal paper names as uncharacterized.

The new content in the Codex attempt is narrower than its label suggests:
- The weighted converse $x+2y\le T$ already appears with general edge capacities as KATW
  eq. (26).
- What is new is the matching achievability for the 5-parameter family and the exact,
  non-asymptotic success probability above capacity.

Both are correct and I checked both independently. Both are routine, and neither is
paper-worthy on its own. The Codex type `full-solution-claim` should be relabelled `partial-result`.

## Approach

1. Read the problem file and the Codex attempt. There is no paired frozen Lean statement
   (`lean_status: pending`; grep of `lean/InfoTheory/Problems/` finds no two-unicast or GNS module).
2. Read the primary sources directly:
   - the NetCod 2011 PDF (author copy linked by Codex);
   - arXiv:1506.01105v1, the preprint of the IEEE T-IT 2018 journal paper;
   - arXiv:1705.02704v2 (Fahim–Cadambe).

   The local copies were made with `pdftotext`. I also rendered KATW Fig. 3 to compare topologies.
3. Re-derived every step of Codex Claims 1–3 by hand. Checked the cut formula, the coding scheme
   and the entropy inequality with exact or exhaustive computation
   (`code/referee_crossfire_check.py`).

## Claims

1. **[proved]** (cited) The catalog statement "$\mathcal C(G)=\mathcal R_{\rm GNS}(G)$ for every
   DAG with rational capacities" is false. It was refuted by KTA 2011 §IV-C (zero-error) and by
   KATW §III-C (vanishing error, arXiv v1 eqs. (11)–(26)), using the unit-capacity Crossfire
   network. There, $(1,2)\in\mathcal R_{\rm GNS}$ but every achievable pair satisfies $R_1+2R_2\le 4$.
   The counterexample matches the catalog's formulation exactly:
   - The catalog's "GNS cut" is word for word KTA's "GNS set" (no $s_1\!\to\!t_1$, $s_2\!\to\!t_2$
     path, and no $s_2\!\to\!t_1$ **or** no $s_1\!\to\!t_2$ path).
   - The region (individual min-cuts plus the GNS sum bound) is KTA's GNS outer bound.
   - Capacities are edge capacities and all equal 1, so they are rational.
   - The capacity notion is vanishing error with closure, which KATW treat.

   Hence the entry is a **catalog error**, not an open problem.
2. **[proved]** Codex Claim 2 is correct. For the 5-parameter family the GNS region is
   $\{x\le\min(a,P),\ y\le Y,\ x+y\le S\}$, and the capacity region is that region intersected
   with $x+2y\le T$. All rational points are achievable with zero error by binary vector-linear
   codes.
3. **[proved]** Codex Claim 3 is correct. The setting: rational $(x,y)\in\mathcal R_{\rm GNS}$,
   message sets of sizes exactly $2^{nx},2^{ny}$, edge alphabets of size at most $2^{nc_e}$, and
   arbitrary randomized codes (coins independent of the messages). Then the largest joint
   success probability is exactly $2^{-n[x+2y-T]_+/2}$ for every $n$ that clears all denominators.
4. **[proved]** (cited) Codex's graph is the KATW Crossfire network with one change: the
   $s_1$-side bottleneck sits on a source trunk $F$ instead of on the final edge into $t_1$. The
   correspondence is $e_1=U$, $e_2=V$, $e_3=C$, $e_4=D$, with the same functional dependencies.
   KATW eq. (26) already states the converse with general capacities:
   $R_1+2R_2\le C_{e_1}+C_{e_2}+C_{e_3}+C_{e_4}$. The new content of Codex's Claim 2 is therefore
   only the matching achievability for unequal weights.
5. **[proved]** (cited) Two-unicast feasibility at small integer rate pairs already embeds the
   hard problems. KATW eq. (29) gives $(1,\dots,1)_{k}\preceq(k-1,k)$, so deciding $(2,3)$ in
   two-unicast is at least as hard as deciding $(1,1,1)$ in 3-unicast. KATW Thms. 7–8 give
   two-unicast instances at $(9,10)$ where non-linear coding beats linear coding, and at $(5,6)$
   where non-Shannon inequalities are needed. Separately, $(1,1)$ with integer capacities is solved
   (Wang–Shroff 2010; Shenvi–Dey).
6. **[heuristic]** I found no later paper that characterizes feasibility of $(1,2)$ in
   integer-capacity two-unicast DAGs. KATW (2018) state that no result does so "even for the
   second simplest instance of the rate pair (1, 2)". This is the recommended replacement problem
   (see Details §5).

## Details

### 1. Scope check of the refutation (Claim 1)

- **GNS definition.** KTA 2011, §III states Theorem 2 and the GNS set definition. KATW Theorem 1
  defines "GNS-cut" identically. The catalog's $\mathcal R_{\rm GNS}$ is KTA's "GNS outer bound"
  region, $\{R_1\le c(s_1;t_1),R_2\le c(s_2;t_2),R_1+R_2\le c_{\rm gns}\}$.
- **Capacities and model.** KTA allow $C_e\in\mathbb R_{\ge0}\cup\{\infty\}$ and the Crossfire
  edges are all unit, so the catalog's positive-rational restriction is met.
  - The 2011 paper proves $R_1+2R_2\le4$ for zero-error block codes.
  - KATW §III-C redo it with Fano for vanishing error, which is the catalog's notion.
  - Both models are edge-capacity DAG models, as in the catalog.
- **Typos in KATW v1** (both confirmed). They are harmless to the result.
  - The line after (26) reads "$R_1+R_2\le\ldots=4$" but should read $R_1+2R_2\le4$.
  - Step (22)→(23) writes $I(X_{e_3},X_{e_4};W_2)$ as if it were $H(W_2)$. It drops
    $H(W_2|X_{e_3},X_{e_4})$, which is a Fano term and vanishes after normalization.
- **Further errors in the catalog file** (recommendations only; I did not edit `problems/`):
  - `posed_year: 2014` and "Kamath, Tse and Anantharam (2014) introduced the GNS outer bound and
    conjectured that it is tight ... this remains unproven" are wrong.
    - The bound was introduced at NetCod 2011, Beijing.
    - The authors only remark that two of its properties "suggest that the bound may be tight",
      and then give a counterexample in the same paper.
    - There is no "Kamath–Tse–Anantharam conjecture".
  - The reference "Generalized network sharing outer bound and the two-unicast problem, IEEE
    Trans. Inf. Theory, 2014" conflates two papers.
    - That title is the NetCod 2011 paper.
    - The journal paper is S. Kamath, V. Anantharam, D. Tse and C.-C. Wang, "The two-unicast
      problem," IEEE Trans. Inf. Theory, vol. 64, no. 5, pp. 3865–3882, 2018 (DOI
      10.1109/TIT.2016.2628797; bibliographic data taken from the researchr/dblp record, not
      from the journal page). Its preprint is arXiv:1506.01105.
  - "What is known" should state that GNS is not tight in general (KTA 2011; KATW 2018), and that
    it is not tight even for two-unicast-Z (Fahim–Cadambe, arXiv:1705.02704).

### 2. Weighted family (Claim 2): independent re-derivation

The graph as Codex gives it is acyclic (checked in code). For the cuts, a brute force over all
$2^{15}$ edge subsets matches Codex's formula on 60 random rational instances
($a,p,q,r,d\in\{k/j: 1\le k\le12, 1\le j\le4\}$): $c(s_1;t_1)=\min(a,P)$, $c(s_2;t_2)=Y$ and
$c_{\rm gns}=\min(a+Y,S)$. At unit capacities this gives $(1,2,3)$, so $(1,2)\in\mathcal R_{\rm GNS}$.
Here $a+Y$ is redundant given $x\le a$ and $y\le Y$.

**Converse.** I used the standard Fano route rather than Codex's coin-averaging, as a
cross-check. Use base-2 logarithms, independent uniform $A,B$, and per-message error at most
$\varepsilon$, with coins fixed and $\epsilon_n:=1+\varepsilon n(x+y)$. The functional dependencies are:
- $V=f(B)$, $D=f(A,V)$ and $C=f(A,U)$;
- $t_1$ sees $(U,V,D)$ and $t_2$ sees $(C,D)$.

Fano gives $H(A|U,V,D)\le\epsilon_n$ and $H(B|C,D)\le\epsilon_n$. Then:
- $H(A,B)\le H(U,V,D)+H(A|UVD)+H(B|A,U,V,D)\le H(U,V)+H(D|V)+2\epsilon_n$, because $C$ is a
  function of $(A,U)$.
- $H(D|V)=H(D|B)+I(D;B|V)$, and $I(D;B|V)\le I(A;B|V)=0$ when $A\perp B$ and $V=f(B)$.
- $H(D|B)=H(D,B)-H(B)\le H(C,D)+\epsilon_n-H(B)$.

So $n(x+2y)\le H(U,V)+H(C,D)+3\epsilon_n\le nT+3\epsilon_n$, which gives $x+2y\le T$. Together
with the cut bounds, the outer region is $\{x\le\min(a,P),y\le Y,x+y\le S,x+2y\le T\}$.

Codex's own success-set route is also valid:
- On the success set all four dependencies hold pointwise.
- The term $I(A;B)$ appears because the conditional law is no longer a product. It is absorbed
  into $H(A,B)+H(B|A)$.
- Jensen applied to $\sum_a n_a\log n_a$ gives $H(B|A)\ge\log(bM_2)$.

**Achievability.** I checked by hand every slot count in Codex's two XOR operations.
- **Operation 1** ($B$ stream 1 on $U$ XOR fresh $A$): $z$ cancels the $A$ bit; $t_1$ cancels the
  $B$ bit using a spare slot on $V$.
- **Operation 2** ($B$ stream 2 on $D$ XOR fresh $A$ at $k$): $t_1$ cancels using $V$; $t_2$
  cancels using an $A$ copy on a spare slot of $C$.
- **Capacities:** $|V|=l+\min(m,q-l)\le q$ and $|C|=m+\min(l,r-m)\le r$.
- **Identity:** $P-y+\min(m,q-l)+\min(l,r-m)=P-(y-q)_+-(y-r)_+=\min(P,S-y,T-2y)$, independent of
  the split $m+l=y$. This was checked symbolically in three cases and exhaustively on 12,544
  integer cases.

All vertices of the polytope have denominators of at most 2. The breakpoints are
$y=q$, $r$, $(q+r)/2$, $(T-a)/2$, $S-a$ and $Y$. So block length 2 realises every vertex.

The script implements the scheme bit by bit and checks it with zero error at 2003 (instance,
point) pairs. Inputs are exhaustive whenever $x+y\le10$, and capacities are doubled on half the
instances so that half-integer vertices are hit. It also checks every split $m$ for
$(a,p,q,r,d)=(3,2,2,2,2)$.

### 3. Exact success probability (Claim 3)

- **Converse.** Fix the coins. Let $N=bM_1M_2$ be the number of successful pairs, uniform on
  the success set. Then $H(A,B)=\log N$ and $H(B|A)\ge\log(N/M_1)$, so
  $n(x+2y)+2\log b\le H(U,V)+H(C,D)\le nT$. Hence $b\le2^{-n\delta}$ with
  $\delta=[x+2y-T]_+/2$, and averaging over coins preserves the bound.
- **Achievability.** $\delta\le y$ because $x\le P\le T$. The pair $(x,y-\delta)$ lies in the
  region of Claim 2, and decreasing $y$ keeps every other constraint. Send it with zero error,
  then guess $n\delta$ bits of $B$.
  - Codex's choice $m=\min(y-\delta,p,r)$ gives $l\le\min(q,d)$, because $y\le Y$.
  - Exhaustive check: unit Crossfire, $n=2$, $(x,y)=(1,2)$ gives success probability exactly
    $32/64=2^{-1}=2^{-n/2}$.
- **Caveats.**
  - The statement is only for $(x,y)$ inside GNS. Outside it, other cuts would contribute and
    no claim is made.
  - The exactness relies on message sizes being exactly $2^{nx},2^{ny}$ and on hard alphabet
    caps.

Code check [4] tests the success-set inequality
$H(A,B)+H(B|A)\le H(U,V)+H(C,D)$ on 2,994 random deterministic codes on the actual graph, with
alphabets 2–4 and majority decoders. There were no violations, and the maximum of LHS−RHS was 0,
attained by trivial codes. It also tests the alphabet-size form
$\log(M_1M_2^2)+2\log b\le4\log K$.

### 4. Novelty and significance

**Searches.**
- WebSearch queries:
  - "crossfire network two-unicast capacity region GNS bound";
  - "Zeng Cadambe Médard generalized network sharing bound tight";
  - "two-unicast (1,2) feasibility characterization";
  - "exact success probability exponent network coding strong converse multiple unicast".
- Abstracts and records read: the arXiv abstract of Kosut–Kliewer (arXiv:1706.08172); the
  records of Zeng–Cadambe–Médard (ISIT 2013, "On the tightness of the generalized network
  sharing bound for the two-unicast-Z network"; Allerton 2012, edge-reduction lemma); and
  Shenvi–Dey (arXiv:0909.5268).
- Kamath–Tse–Wang, "Two-unicast is hard" (ISIT 2014) is subsumed by KATW §IV. I did not read
  its PDF separately.
- I did not access Huang–Ramamoorthy (3-source 3-terminal DAGs). It concerns 3-unicast and is
  not GNS-specific, so it is not relevant to the weighted Crossfire family.

**Findings.**
- None of these gives the weighted Crossfire capacity region or an exact success probability
  for a two-unicast network.
- Kosut–Kliewer give general links between strong converses and edge removal, not explicit
  exponents for this network.

**Assessment.**
- The weighted achievability is a routine extension of KATW's $(1,1.5)$ scheme: routing plus two
  butterfly-style XOR operations.
- The exponent result follows from guessing plus a success-set version of a known inequality.

Scores against the *IEEE T-IT* bar:

| Axis | Score |
|---|---|
| Correctness | 5 |
| Novelty | 2 |
| Significance | 1–2 |
| Exposition | 3 |

**Not paper-worthy** as a Full Paper or a Note: Novelty and Significance are $\le2$, so the
verdict is archive.

**Strongest case for rejection.** The headline "disproof" is a 2011 result by the bound's
inventors. The general-capacity converse is printed in KATW (26). The rest is one hand-built
5-parameter family with no structural insight into which networks make GNS loose.

### 5. Recommended catalog replacement (sharper and still open to my knowledge)

**Replacement (rate (1,2) feasibility).** Let $G$ be a directed acyclic two-unicast network
with integer edge capacities. Give a necessary and sufficient, polynomial-time-checkable
graph-theoretic condition for $(1,2)$ to be achievable, or prove that no such condition exists
unless P = NP. At minimum, decide one of the following:
- whether $(1,2)$-feasibility on unit-capacity DAGs coincides with the Shannon LP outer bound;
- whether it coincides with $\mathbb F_2$ vector-linear solvability at a bounded block length.

Rationale:
- $(1,1)$ is solved (Wang–Shroff 2010; Shenvi–Dey, arXiv:0909.5268).
- $(2,3)$ already embeds 3-unicast $(1,1,1)$ (KATW (29)). The pairs $(9,10)$ and $(5,6)$ already
  need non-linear codes and non-Shannon inequalities respectively (KATW Thms. 7–8).
- KATW name $(1,2)$ explicitly as uncharacterized.
- The Crossfire network shows that the answer cannot be "GNS", because there $(1,2)$ is
  GNS-feasible but infeasible.

**Alternative.** Characterize the two-unicast DAGs on which GNS is tight, for example by an
excluded-minor or "Crossfire-free" structural condition.

**Lean.** No frozen statement exists. If one is written, it should encode zero-error
asymptotic or vanishing-error feasibility of $(1,2)$, and cite KATW (T-IT 2018) as the source of
the open question.

### 6. Corrections to the Codex file (recommended, not applied)

- `type: full-solution-claim` should become `partial-result`. The disproof is a citation, and
  Codex's own Claim 1 says "This is the known separation". Its `[proved]` labels are accurate.
- Its reference "the 2026 Langberg–Médard preprint (arXiv:2610.33655)" is misattributed.
  - That arXiv record is S. Liu, Z. Li and B. Li, "When Multiple-Unicast Feasibility Is
    Equivalent to Single-Sink Routability" (Oct. 2026).
  - It proves *the Langberg–Médard conjecture*; it is not by Langberg and Médard.
- Its remarks about the KATW typos after (26) and in (23) are correct (verified above).

## Verification

Reproduce with:

```
python3 attempts/two-unicast-gns-tightness/code/referee_crossfire_check.py
```

The run takes about 13 s, and the saved output is in `code/referee_crossfire_check.out`. Fixed
seeds are 1, 2 and 3, and arithmetic is exact (`fractions.Fraction`, integers). The checks are:

| Check | What it tests | Result |
|---|---|---|
| [1] | Cut formulas vs brute force over $2^{15}$ subsets | 60 instances, 0 mismatches |
| [2] | Slot identity | 12,544 cases, 0 failures |
| [3] | Bit-level scheme | 2003 points decoded with zero error |
| [4] | Success-set entropy inequality | 2,994 random codes, 0 violations |
| [5] | Unit Crossfire success probability at $n=2$ | exactly $1/2$ |

What these checks do not establish:
- The converses rest on the hand proofs in §2–3. Check [4] is only a sanity check of the
  inequality on small random codes.
- Novelty is bounded by the searches listed in §4.

No Lean work was done, per instructions.

## Dead ends

- **Topology comparison.** I tried to decide whether Codex's graph is *literally* the KATW
  Crossfire network. It is not: KATW put the $R_1\le1$ bottleneck on the last edge into $t_1$
  (Fig. 3(b) carries $[a_1;a_2]$ there over two steps), while Codex uses a source trunk $F$. The
  functional-dependence skeleton $(e_1,e_2,e_3,e_4)=(U,V,C,D)$ is identical, so the KATW
  converse transfers verbatim. Only the location of the $R_1$ cut differs.
- **Machine check of the converse.** I considered checking $x+2y\le T$ with a Shannon-LP solver
  over all 17 edge and message variables. That means $2^{17}$ joint entropies, which is too large
  for a quick check and unnecessary given the 4-line hand proof. It was not done.

## References

- Prior attempt: `attempts/two-unicast-gns-tightness/2026-12-12-codex-new-r1-b.md`.
- S. Kamath, D. Tse, V. Anantharam, "Generalized network sharing outer bound and the two-unicast
  problem," Proc. Int. Symp. Network Coding (NetCod), Beijing, 2011. Author copy at
  web.eng.ucsd.edu/~sukamath/GNS_Kamath_Tse_Anantharam.pdf. I read §III (Theorem 2, GNS set
  definition), §IV-C and Fig. 5.
- S. Kamath, V. Anantharam, D. Tse, C.-C. Wang, "The two-unicast problem," IEEE Trans. Inf.
  Theory 64(5):3865–3882, 2018. I read arXiv:1506.01105v1:
  - §I (open status of $(1,2)$);
  - §III-C, Fig. 3 and eqs. (11)–(26);
  - eqs. (28)–(29) and Thms. 5–8.
- M. Fahim, V. R. Cadambe, "Linear network coding for two-unicast-Z networks: a commutative
  algebraic perspective and fundamental limits," arXiv:1705.02704v2. I read the abstract: GNS is
  not tight for two-unicast-Z.
- W. Zeng, V. Cadambe, M. Médard, "On the tightness of the generalized network sharing bound for
  the two-unicast-Z network," ISIT 2013. I saw only the bibliographic record and summary.
- C.-C. Wang, N. B. Shroff, "Pairwise intersession network coding on directed networks," IEEE
  Trans. Inf. Theory 56(8):3879–3900, 2010. Cited via KATW and KTA.
- K. Shenvi, B. K. Dey, "A simple necessary and sufficient condition for the double unicast
  problem," arXiv:0909.5268. I saw the title and record.
- O. Kosut, J. Kliewer, "Strong converses are just edge removal properties," arXiv:1706.08172. I
  read the abstract.
