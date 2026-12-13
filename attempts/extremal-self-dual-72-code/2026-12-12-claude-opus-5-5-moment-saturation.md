---
problem: extremal-self-dual-72-code
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I independently checked the quadruple-count ("fourth moment") interval in
`2026-12-12-codex-new-r1-h.md` and found it correct. I then showed that neither
endpoint can be improved from the information that attempt uses. Both endpoints
are attained exactly by feasible points of the underlying moment program, and
this does not change when the caps on coset sizes are tightened. Three further
routes also give no contradiction: a random-block model, a pair-local linear
program, and the Cauchy–Schwarz pair-side bound. The random-block model puts
$T_4$ about 27% above the proved lower bound, deep inside the interval, so this
method is unlikely ever to exclude the code. Existence of a Type II
$[72,36,16]$ code remains open.

## Approach

Notation follows the codex attempt. $C$ is a putative extremal Type II
$[72,36,16]$ code and $B$ is its set of $A=249\,849$ minimum words (blocks of a
$5$-$(72,16,78)$ design). Let $E=2310A$ count the ordered pairs of blocks that
meet in $8$ points. Write $T_4=\sum_{x\ne0}|B\cap(x+B)|^2$, and let $N_t$ count
the ordered triples of blocks that pairwise meet in $8$ points with common part
$t$. The codex attempt proves
$T_4=7\,569\,175\,455\,000+N_6+7N_7+33N_8$ (its Claim 1) and
$T_4\in[7\,629\,528\,979\,440,\;7\,861\,612\,716\,144]$ (its Claim 2).

A contradiction would need an upper bound on $T_4$ below a lower bound. The plan
was:

- check the codex argument;
- set up the exact moment program behind Claim 2 and solve it, to see whether
  the interval can be shrunk at all;
- add three independent sources of information: the pair (block–block) side,
  coset nonnegativity, and a pair-local linear program with design moments;
- estimate where the true $T_4$ should lie.

## Claims

1. **[proved]** Claim 1 and Claim 2 of `2026-12-12-codex-new-r1-h.md` are correct.
   I checked the combinatorial counts by exhaustive enumeration over Venn regions
   and the arithmetic in exact rationals. The checked counts are $560$ nines per
   ordered $8$-pair, and $0,0,8,28,40$ nines per ordered triple of type
   $t=4,5,6,7,8$.
2. **[proved]** **Saturation.** Consider the moment program the codex attempt
   uses. Its variables are the class counts $d_a$ ($a\in\{0,\dots,73\}$) and
   $l_a$ ($a\in\{0,\dots,65\}$), together with $N_6,N_7,N_8\ge0$. Its constraints
   are:
   - the moments $D_0,D_1,D_2$ and $L_0,L_1,L_2$;
   - $D_3+L_3=560E$;
   - $L_3=N_7+8N_8$ and $D_4+L_4=8N_6+28N_7+40N_8$;
   - $N_8\le4E$ and the six-set bound $N_6+7N_7+28N_8\le U_6$.

   This program has feasible points with $T_4$ equal to each endpoint of Claim 2.
   The minimum point is integral: $D$-class counts $7\,976\,290\,520$,
   $13\,192\,027\,200$, $10\,626\,910\,800$ and $1\,077\,348\,888$ at
   $a=1,2,4,5$; $L$-class counts $337\,129\,584$, $549\,667\,800$ and
   $586\,312\,320$ at $a=0,2,3$; $N_8=0$, $N_7=(128/21)E$ and
   $N_6=(1300/21)E$. The maximum point is fractional, with $D$-support
   $\{1,2,3,4\}$, $L$-support $\{1,3,7,64\}$ and $N_8=4E$. So the interval of
   Claim 2 is exactly the optimum of that program, and only new constraints can
   shrink it.
3. **[heuristic]** (floating-point linear programming, HiGHS) The two endpoints
   do not move when the coset caps are tightened. I tried
   $\max a_9\in\{73,20,10\}$ on $D$ and $\max m_S\in\{65,20,10\}$ on $L$. The
   upper endpoint is set entirely by the six-set bound: without it the maximum
   rises to about $2254E$ above the base constant. The lower endpoint depends
   only on the moments up to degree $3$.
4. **[proved]** **Coset rigidity.** For every odd coset, the full weight
   distribution is an affine function of $(a_1,a_3,a_5,a_7,a_9)$. The same holds
   for every even coset and $(a_0,a_2,\dots,a_{10})$. In particular
   $S_{16}=-715+256(545a_1+154a_3+38a_5+7a_7+a_9)$ on odd cosets, and on even
   cosets
   $S_{16}=-1287+64(3924a_0+1187a_2+320a_4+69a_6+12a_8+a_{10})$.
   Nonnegativity and integrality of all coefficients allow these $a_9$ values:
   - $D$ class (no vector of weight at most $7$): $0\le a_9\le73$;
   - $L$ class (weight-$7$ leader): $0\le a_9\le74$.

   For an even coset with a weight-$6$ leader $Q$, the number $m_Q$ of blocks
   through $Q$ satisfies $m_Q\le78$. None of these beats the elementary bounds
   (Fisher: $a_9\le72$ on $D$ and $m_S\le65$ on $L$; the $5$-design gives
   $m_Q\le78$).
5. **[proved]** **Weight-20 rigidity.** Every weight-$20$ codeword meets exactly
   $1258,40800,121380,74460,11475,476$ blocks in $0,2,4,6,8,10$ points. As a
   consequence, the pair-side contributions to $T_4$ are exactly
   $A\cdot2310^2+A_{20}\cdot476^2=5\,435\,763\,814\,404$ from codewords of weight
   $16$ and $20$. With integer-rounded Cauchy–Schwarz on the weight-$24,28,32$
   classes, this gives $T_4\ge7\,595\,059\,854\,852$. That is slightly above the
   Cauchy–Schwarz value $7\,593\,076\,848\,069$ quoted from Shnoudi's preprint
   but below the codex lower bound, so it adds nothing.
6. **[heuristic]** **Pair-local linear program.** Fix an ordered pair of blocks
   meeting in $8$ points, and let $\tau_t$ count the third blocks of type $t$.
   I imposed these constraints:
   - all $126$ aggregated $5$-design moment equations relative to the regions
     $(P,U,V,O)$;
   - $\tau_8\le4$;
   - caps on the number of blocks through an $s$-set: $78$ for $s=6$, $65$ for
     $s=7$, $6$ for $s=8$, and $1$ for $9\le s\le12$.

   Under these constraints, $\tau_6+7\tau_7+33\tau_8$ can still reach about
   $978$. That is weaker than the global codex value $506.7$ (per ordered
   $8$-pair), so local design information cannot improve Claim 2.
7. **[heuristic]** **Where $T_4$ probably is.** In a random-block model, other
   blocks behave like uniform $16$-sets conditioned to meet $b_1$, $b_2$ and
   $b_1+b_2$ in an even number of at most $8$ points. The model calibrates to
   $2211$ blocks meeting $b_1$ in $8$ points; the exact count is $2310$. It
   predicts $(N_6+7N_7+33N_8)/E\approx132.5$, so
   $T_4\approx7.6457\times10^{12}$. The proved interval is $[104.57,506.69]$ in
   the same units. A contradiction would need the upper side cut by a factor of
   at least $4.65$, down below a value that this model expects to be about $27\%$
   too small to be the truth. The fourth moment of $S_{16}$ is therefore very
   unlikely to rule out the code.

## Details

**Claim 1.** I re-ran the codex Python script, which reproduced
$7569175455000$, $7629528979440$ and $7861612716144$. I also enumerated the
Venn regions of three blocks that pairwise meet in $8$ points with common part
$t$. The region sizes are forced:

- common to all three: $t$;
- each exclusive pair region: $8-t$;
- each single region: $t$;
- outside: $48-t$.

Counting $9$-sets $u$ with $|u\cap b_i|=8$ for all $i$ gives
$\{t\mapsto 0,0,8,28,40\}$ for $t=4,\dots,8$; see `verify_counts.py`. The range
$t\ge4$ is forced because $b_3$ meets the block $b_1+b_2$ in $16-2t\le8$ points.
I also re-derived the following steps of the six-set bound:

- $\sum_Q h=28E$;
- $\sum_Q m(m-1)=A(34496+28\cdot2310)$;
- the inequality $(m-13)h\le91(m-12)(m-13)$, using $h\le m(m-1)$, $m\le78$
  and $(m-14)(m-78)\le0$;
- $N_8\le4E$, since at most $6$ blocks contain any $8$-set: an odd sum of $7$
  such blocks would have weight $64$.

**Claim 2.** `exact_extremals.py` takes the support of each optimum and solves
the equality system on it in exact rationals. On the minimum support this is $7$
moment equations in $7$ unknowns. On the maximum support it is $8$ equations in
$8$ unknowns, with the six-set bound binding and $N_8=4E$. The script then
asserts the following:

- every count is nonnegative and $N_6,N_7\ge0$;
- all constraints hold;
- the identity value equals the direct fourth moment
  $2^{-35}\sum F^4-A^2$, computed from the class distribution;
- the two values are $7629528979440$ and $7861612716144$.

The direct fourth moment includes the fixed classes of weight $1,3,5$. Since
the codex attempt shows that every feasible point satisfies these bounds, the
interval is the exact optimum. Integrality of the minimum point means that no
rounding argument helps the lower end either.

**Claim 3.** `joint2.py Dmax Lmax useU6` solves the same program in floating
point with rescaled variables. I checked each optimum against the direct
fourth moment. An earlier unscaled version returned a spurious optimum near
$7.582\times10^{12}$, which the direct evaluation exposed. That is why the
endpoints are certified only by the exact check of Claim 2.

**Claim 4.** For an odd coset $v+C$, character orthogonality and self-duality give
$a_j=2^{-35}\bigl(K_j(0)+\sum_{w\in\{16,20,24,28,32\}}S_wK_j(w)\bigr)$, where
$S_w=\sum_{|c|=w}(-1)^{v\cdot c}$. Here $S_{72-w}=-S_w$ and $S_{36}=0$. The
$5\times5$ system for $j=1,3,5,7,9$ is invertible, so all $a_j$ follow. For
even cosets, $S_{72-w}=S_w$, and the unknowns $S_{16},\dots,S_{32},S_{36}$ are
fixed by $j=0,2,\dots,10$. The scripts are `coset.py`, `evencoset.py` and
`evs.py`. As a sanity check, the even-coset formula returns $S_{16}=A$ for the
code itself.

**Claim 5.** A block $b\ne x$ meets a weight-$20$ codeword $x$ in an even number
$i$ of points with $|b+x|=36-2i\ge16$, so $i\in\{0,2,\dots,10\}$. The six
$5$-design moment equations $\sum_i\binom is n_i=\lambda_s\binom{20}s$
($\lambda_s=A\binom{16}s/\binom{72}s$) determine all six $n_i$. As a check,
$A_{20}\cdot476=A\cdot34496$. The bound $T_4\ge7\,595\,059\,854\,852$ comes from
`pairs.py`, together with the linear-programming ranges $n_{12}\in[0,552]$
(weight 24), $n_{14}\in[0,241]$ (weight 28) and $n_{16}\in[0,150]$
(weight 32).

**Claim 6.** See `pair_local_lp.py`. The patterns $(p,u,v,o)$ of a third block
must satisfy $p+u$, $p+v$ and $u+v$ in $\{0,2,4,6,8\}$; $b_1$, $b_2$ and
$b_1+b_2$ are fixed. The cap of $65$ on blocks through a $7$-set is Fisher's
inequality. Their $9$-point remainders lie in $65$ points and pairwise meet in
exactly one point, with Gram matrix $8I+J$. The cap of $1$ for $s\ge9$ holds
because two distinct blocks meet in at most $8$ points.

**Claim 7.** See `heuristic_tau.py`. Under the model, the $\tau_t$ for
$t=4,\dots,8$ are $16.2$, $73.0$, $65.4$, $9.16$ and $0.092$.

## Verification

All scripts are in `attempts/extremal-self-dual-72-code/claude-opus-5-5-code/`
and run under Python 3. `joint2.py` and `pair_local_lp.py` also need numpy and
scipy (HiGHS); the others need nothing beyond the standard library.

- `we.py`: Gleason weight enumerator ($A_{16}=249849$, $A_{20}=18106704$, …).
- `verify_counts.py`: brute-force check of the counts $560$ and $0,0,8,28,40$
  behind codex Claim 1.
- `exact_extremals.py`: exact-rational proof of Claim 2. It asserts the endpoint
  values.
- `joint2.py [Dmax Lmax useU6]`: the floating-point linear program of Claim 3.
- `coset.py`, `evencoset.py`, `evs.py`: Claim 4.
- `pairs.py`: Claim 5.
- `pair_local_lp.py`: Claim 6.
- `heuristic_tau.py`: Claim 7.

There is no frozen Lean statement (`lean_status: pending`), so no formal work
was attempted. Claims 1, 2, 4 and 5 are finite exact computations that could
later be certified in Lean. No independent human review has been done.

## Dead ends

- **Moment program behind the codex interval.** It is saturated (Claim 2). Its
  lower endpoint is attained by an integral class distribution. Its upper
  endpoint is entirely the six-set bound $U_6$ plus $5\cdot4E$. Better caps on
  coset sizes change nothing (Claim 3).
- **Coset nonnegativity.** It gives $a_9\le73$ and $m_S\le74$, both weaker than
  Fisher. On even cosets it gives $m_Q\le78$, no better than the design
  (Claim 4).
- **Pair side.** Codewords of weight $16$ and $20$ have constant $r$. Cauchy–Schwarz
  on the weight-$24,28,32$ classes gives only $7.595\times10^{12}$, which is
  below the coset lower bound. The upper bounds from the same classes
  ($n_{12}\le552$, and so on) are useless (Claim 5).
- **Pair-local design linear program.** Its maximum is $978E$, against $506.7E$
  from the global argument (Claim 6). A fixed pair does not see the global
  shortage of $6$-sets that carry many blocks.
- **Triangle counting in $6$-set graphs.** Join two blocks through a $6$-set $Q$
  when they meet in $8$ points. This graph has independence number at most $6$
  (disjoint $10$-sets in $66$ points) and clique number at most $66$ (Fisher,
  Gram $8I+2J$). Both facts constrain the graph from the wrong side, or too
  weakly, to cut $\sum_Q(\text{ordered triangles})=N_6+7N_7+28N_8$ by the factor
  $4.65$ needed. The only second-order data available are $\sum m$,
  $\sum m(m-1)$ and $\sum h$. A third-moment identity for $6$-set degrees would
  be needed, and none follows from the $5$-design property.
- **Possible next step, not completed.** By Claim 4, an even-coset version of
  the fourth-moment identity is available. It involves cosets with a weight-$6$
  leader and cosets of minimum weight at least $8$, with
  $S_{16}=64(12a_8+a_{10})-1287$ on the latter. It would give a second exact
  expression for $T_4$, now involving $N_4$ and $N_5$ and mixed
  $(a_8,a_{10})$ moments. Comparing it with the odd-coset identity could yield a
  new linear relation among the $N_t$. I did not derive the mixed counts. By
  Claim 7, even this would most likely only sharpen the interval, not close it.

## References

- `attempts/extremal-self-dual-72-code/2026-12-12-codex-new-r1-h.md` (verified
  above; its Claims 1–2 reproduced exactly).
- C. L. Mallows and N. J. A. Sloane, "An upper bound for self-dual codes,"
  *Inform. Control* 22 (1973): weight enumerator; recomputed in `we.py`.
- E. F. Assmus and H. F. Mattson, design theorem: the minimum words hold a
  $5$-design. Standard; not re-read.
- J.-H. Baek and J.-L. Kim, arXiv:2612.10610 (v1, 7 Dec 2026). I checked the
  abstract page only. It claims $|\mathrm{Aut}(C)|\le2$ by excluding order $3$
  and $5$ and the Klein four-group, independently of preprints by Tomar and by
  McGuire. These results are unrefereed and were not used here.
- M. Borello, F. Dalla Volta, G. Nebe, arXiv:1303.4899; M. Borello,
  arXiv:1304.7162; V. Yorgov and D. Yorgov, arXiv:1310.2570. These are the
  earlier automorphism exclusions, located by web search; I read the abstracts
  only.
- Novelty check: I searched the web for the parameters together with
  "automorphism group 2026" and checked the prior attempt and its cited
  Shnoudi preprint, as quoted there. I make no priority claim for Claims 4–5.
  Coset weight distributions of extremal codes being fixed by their low-weight
  part is classical in spirit. As far as I know, Claim 2 (exact saturation of
  the codex interval) and the Claim 7 estimate are new, but both are about a
  2026 attempt, not about the literature.
