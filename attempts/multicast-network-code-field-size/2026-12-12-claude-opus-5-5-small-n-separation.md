---
problem: multicast-network-code-field-size
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not settle the growth of $q_{\min}(N,3)$. What I do get is an exact separation between rates three
and two at small $N$. Three explicit rate-3 networks, with 3, 5 and 6 sinks, need fields of size at
least 3, 4 and 5. Every rate-2 network with that many sinks is solvable over $\mathbb F_2$, $\mathbb F_3$
and $\mathbb F_3$ respectively, by the exact formula of Fragouli and Soljanin. So the rate-2 formula does
not carry over to rate 3, and a 6-sink rate-3 network already needs what a rate-2 network needs 11 sinks
for. An exhaustive search over all point circuits with at most four coding points shows that these are
the cheapest such examples inside that space. I also give a precise reason why the natural
asymptotic generalisations of these gadgets stall at the known order $\sqrt{2N}$.

## Approach

The Fragouli–Soljanin monograph, after proving the rate-2 formula, says that a network with $h$ sources can
need the rate-2 alphabet, and that "the interesting question is whether there are networks that require
larger alphabet" (Network Coding Fundamentals, §7.1.2). The asymptotic form of this question is the catalog
problem. Before attacking the asymptotics I asked the finite question: for small $N$, is
$q_{\min}(N,3)$ larger than $q_{\min}(N,2)$? A rate-3 network reduces to a finite configuration of
points in $\mathrm{PG}(2,q)$ (Lemma 1 below). That makes small instances decidable by exhaustive
enumeration, and each one I found I then proved by hand.

Normalisation: as in the problem file, $q(\mathcal N)$ is the least prime power $q$ for which $\mathcal N$
has a scalar linear solution over $\mathbb F_q$, and $q_{\min}(N,h)$ is its maximum over $N$-sink networks of
min-cut at least $h$. Padding with duplicate sinks shows $q_{\min}(N,h)$ is nondecreasing in $N$.

## Claims

1. **[proved]** *(Point model.)* Take a finite list of "points" $0,1,2,3,\dots$ in which $0,1,2$ stand for
   $e_1,e_2,e_3$ and each point $i\ge3$ has a parent set $P_i$ of earlier points. A list of sink triples is
   given. There is an explicit rate-3 multicast network such that its scalar linear solutions over
   $\mathbb F_q$ correspond exactly to assignments $i\mapsto v_i\in\mathbb F_q^3\setminus\{0\}$ with
   $v_i\in\operatorname{span}(v_p:p\in P_i)$ under which every sink triple is linearly independent. If
   such an assignment exists over some field, every sink has min-cut 3.
2. **[proved]** *(3 sinks.)* The network $\mathcal N_3$ below has no solution over $\mathbb F_2$, but has one
   over every $\mathbb F_q$ with $q\ge3$. Hence $q_{\min}(3,3)=3>2=q_{\min}(3,2)$.
3. **[proved]** *(5 sinks.)* The network $\mathcal N_5$ below is solvable over $\mathbb F_q$ iff $q\ge4$.
   Hence $q_{\min}(5,3)\in\{4,5\}$, while $q_{\min}(5,2)=3$.
4. **[proved]** *(6 sinks.)* The network $\mathcal N_6$ below is solvable over $\mathbb F_q$ iff $q\ge5$.
   ($q=4$ fails because of characteristic 2.) Hence $q_{\min}(N,3)\ge5$ for every $N\ge6$. Every rate-2
   network with $N\le10$ sinks is solvable over every $\mathbb F_q$ with $q\ge4$, and with $N\le 6$ over
   every $q\ge3$. So $q_{\min}(N,3)>q_{\min}(N,2)$ for $N=3$ and for $5\le N\le10$, and the gap at $N=6$ is
   $5$ versus $3$.
5. **[proved]** *(Finite exhaustive search; the computation is the proof.)* Restrict to point circuits with at
   most 4 coding points, each with a parent set of size 2 or 3. The least number of sinks that rules out
   every $\mathbb F_q$ with $q<Q$ is 3 for $Q=3$, 5 for $Q=4$ and 6 for $Q=5$. For rate 2 the corresponding
   counts are 4, 7 and 11. The value 3 for $Q=3$ is optimal among all networks, because 2 sinks are always
   binary-solvable (known two-receiver result).
6. **[sketch]** *(Grid gadget, no asymptotic gain.)* There is a family of rate-3 networks with $m_1$ points on
   one triangle side and $m_2$ on another, plus one free point. Each member is unsolvable exactly when
   $q<m_1+m_2$. Forcing $q\ge M$ with it costs $N=(M^2+M-8)/2$ sinks, against $(M^2-M+2)/2$ at rate 2. It
   beats rate 2 only for $M\le4$.
7. **[heuristic]** The small-$N$ gains come from sinks that both forbid a point on a line and, as a side
   effect, keep the other forbidden points apart. Section "Dead ends" isolates the extremal question a
   $c\sqrt N$ lower bound with $c>\sqrt2$ would need: a three-pencil overlap problem with a sum–product
   flavour. I could not settle it.

## Details

**Claim 1.** Build a network as follows. The source has three out-edges, to relay nodes $R_0,R_1,R_2$. For
each point $i\ge3$ there is a coding node $C_i$ with one in-edge from each $R_p$, $p\in P_i$, and a single
out-edge to a relay $R_i$. Each relay has one out-edge to each child coding node and one to each sink that
uses it. Sink $j$ with triple $\{a,b,c\}$ has in-edges from $R_a,R_b,R_c$.

All information reaches the sinks through the three source edges. So in any solution the source symbols
form a basis, and after a change of basis they are $e_1,e_2,e_3$. A relay has one in-edge, so each of its
out-edges carries a scalar multiple of its input. A zero multiple can only hurt: a sink receiving it fails,
and a child's span only shrinks. So we may take every relay to copy its input, projectively. The out-edge of
$C_i$ carries an arbitrary vector of $\operatorname{span}(v_p:p\in P_i)$. Sink $j$ decodes iff its three
vectors are independent. This gives the correspondence. Min-cut: three independent vectors at a sink force
3 edge-disjoint paths.

**Claim 2.** $\mathcal N_3$ has points $3\in\langle e_1,e_2\rangle$, $4\in\langle e_1,e_3\rangle$ and
$5\in\langle 3,4\rangle$, and sinks $\{e_2,e_3,5\}$, $\{e_2,3,5\}$, $\{e_3,4,5\}$. The sinks force:

- $5$ has nonzero first coordinate;
- $3\neq e_2$ and $5\notin\langle e_1,e_2\rangle$, so the third coordinate of $5$ is nonzero;
- $4\ne e_3$ and $5\notin\langle e_1,e_3\rangle$, so the second coordinate of $5$ is nonzero.

Write $3=(1,a,0)$ and $4=(1,0,b)$. Then $5=\alpha\cdot3+\beta\cdot4=(\alpha+\beta,\alpha a,\beta b)$, which
requires $\alpha,\beta,a,b\ne0$ and $\alpha+\beta\neq0$. Over $\mathbb F_2$ this forces $\alpha=\beta=1$, so
$\alpha+\beta=0$, a contradiction. Over any $q\ge3$ take $\alpha=1,\beta\ne0,-1$. Jaggi et al. give
$q\ge N$ sufficient, so $q_{\min}(3,3)=3$. For rate 2, $\lfloor\sqrt{2\cdot3-7/4}+1/2\rfloor=2$
(Fragouli–Soljanin Thm 7.3).

**Claim 3.** $\mathcal N_5$ has points $p=3\in\langle e_1,e_2\rangle$, $w=4\in\langle e_1,e_3\rangle$,
$u=5\in\langle e_2,w\rangle$ and $v=6\in\langle e_3,p\rangle$. Its sinks are $\{e_1,u,v\}$, $\{e_3,u,v\}$,
$\{e_2,u,v\}$, $\{p,w,u\}$, $\{p,w,v\}$.

Write $p=\alpha e_1+\beta e_2$, $w=\gamma e_1+\delta e_3$, $u=\lambda e_2+\mu w$, $v=\rho e_3+\sigma p$. Then
$\det(p,w,u)=-\lambda\alpha\delta$ and $\det(p,w,v)=-\rho\beta\gamma$, and the three $\det(e_i,u,v)$ force
$\mu,\sigma\ne0$. So all eight coefficients are nonzero. Normalise to $p=(1,a,0)$, $w=(1,0,b)$,
$u=(1,l,b)$, $v=(1,a,r)$ with $a,b,l,r\in\mathbb F_q^*$. The remaining sinks become $l\ne a$, $r\ne b$ and
$lr\ne ab$. With $x=l/a$ and $y=r/b$ we need $x,y\in\mathbb F_q^*\setminus\{1\}$ and $xy\ne1$. This is
impossible when $|\mathbb F_q^*|\le2$, and possible when $q-1\ge3$: take $x=y=g$ with $g^2\ne1$. Jaggi gives
$q\ge5$ sufficient, so $q_{\min}(5,3)\in\{4,5\}$. For rate 2 the formula gives $3$.

**Claim 4.** $\mathcal N_6$ has points $p=3\in\langle e_1,e_2\rangle$, $u=4\in\langle e_3,p\rangle$,
$v=5\in\langle e_1,u\rangle$ and $t=6\in\langle p,v\rangle$. Its sinks are $\{e_2,e_3,t\}$, $\{e_2,e_3,v\}$,
$\{e_2,u,t\}$, $\{e_1,e_3,t\}$, $\{e_3,u,t\}$, $\{e_2,v,t\}$.

- If $p=e_1$, all points lie on $\langle e_1,e_3\rangle$, which kills $\{e_1,e_3,t\}$.
- If $p=e_2$, then $u\in\langle e_2,e_3\rangle$, and a direct computation gives
  $\det(e_2,v,t)=0$.
- So $p=(1,a,0)$ with $a\ne0$. Then $\{e_3,u,t\}$ forces $u=(1,a,c)$.
- If $v=e_1$, then $t\in\langle e_1,e_2\rangle$, which kills $\{e_2,v,t\}$. So $v=(f,a,c)$, and
  $\{e_2,e_3,v\}$ gives $f\neq0$.
- Write $t=\eta p+\theta v=(\eta+\theta f,\,a(\eta+\theta),\,\theta c)$. The six sinks reduce to
  $\theta\ne0$, $a,c\neq0$, $f\notin\{0,1\}$ and, with $\theta=1$, $\eta\notin\{0,-1,-f,1-f\}$.

The excluded set is $-(\{0,1\}+\{0,f-1\})$.

- Over $\mathbb F_3$ the only allowed $f$ is $2$, and the excluded set is all of $\mathbb F_3$.
- Over $\mathbb F_4$ (characteristic 2) $f\in\{\omega,\omega^2\}$, and $\{0,1,f,1+f\}=\mathbb F_4$.
- Over $\mathbb F_2$ no $f$ is allowed.
- For $q\ge5$ at most 4 values are excluded, so some $\eta$ survives.

Fragouli–Soljanin Thm 7.3 gives the rate-2 side. A rate-2 network with $N$ receivers has chromatic number
$k$ with $N\ge k(k-1)/2-k+2$. It is solvable over every $\mathbb F_q$ with $q\ge k-1$, using the $q+1$
vectors $(1,0),(0,1),(1,\alpha^i)$. Forcing $q\ge5$, i.e. $k\ge6$, therefore needs $N\ge11$, and forcing
$q\geq 4$ needs $N\ge7$.

**Claim 5.** Code: `code/search.py` (with `code/gf.py`). It enumerates every circuit with $k$ coding points
whose parent sets have size 2 or 3. A circuit is kept if it is lexicographically minimal under permutations
of $e_1,e_2,e_3$, and 3-parent sets that are generically collinear are dropped. For each kept circuit it
enumerates every projective assignment over each listed $\mathbb F_q$. It records the inclusion-minimal
sets of violated generic triples, and finds a minimum hitting set exactly by branch and bound. Generic
independence of a triple is certified by a nonzero determinant at a random point over $\mathbb F_{1000003}$.
Some genuinely generic triples could be missed this way, which only weakens the search. Every reported
example is re-certified.

Runs:
- `python3 search.py 3 2 3`: 3 sinks, giving $\mathcal N_3$. The same call with $k=1,2$ finds nothing.
- `python3 search.py 3 2,3 6`: 6 sinks.
- `python3 search.py 4 2 2`: nothing; 28000 circuits, 41 s.
- `python3 search.py 4 2,3 5 pruned`: 5 sinks, giving $\mathcal N_5$; 3904 circuits.
- `python3 search.py 4 2,3,4 10 pruned`: 6 sinks, giving $\mathcal N_6$; 3904 circuits.

The minimum hitting set at the end of each run is the least sink count over the searched space. The
symmetry reduction does not change the minima. `code/verify_examples.py` re-checks
$\mathcal N_3,\mathcal N_5,\mathcal N_6$ over $q\in\{2,3,4,5,7,8\}$ by brute force. Output:
`N3 {2: False, 3..8: True}`, `N5 {2,3: False, 4..8: True}`, `N6 {2,3,4: False, 5,7,8: True}`.

**Claim 6.** Points $p_1,\dots,p_{r}\in\langle e_1,e_2\rangle$ and $w_1,\dots,w_s\in\langle e_1,e_3\rangle$,
plus $z\in\langle e_1,p_1,w_1\rangle$. Use the coordinates $p=(\alpha,1,0)$ and $w=(\beta,0,1)$, in which
$e_2\leftrightarrow\alpha=0$ and $e_3\leftrightarrow\beta=0$, and let $z=(1,y,s)$. Then
$\det(p,w,z)=1-\alpha y-\beta s$. With sinks $\{p,w,z\}$ for all $p\in P=\{e_2,p_i\}$ and
$w\in Q=\{e_3,w_j\}$, plus sinks forcing the $\alpha$'s distinct and finite (likewise the $\beta$'s) and
$y,s\ne0$, solvability becomes: there exist $y,s\ne0$ with $1\notin yA+sB$. Here
$A\ni0$, $B\ni0$, $|A|=m_1$ and $|B|=m_2$.

- If $m_1+m_2>q$, then $yA+sB=\mathbb F_q$ by pigeonhole.
- Otherwise pick $g\notin B$ and $A\subseteq\mathbb F_q\setminus(g-B)$ with $0\in A$, then rescale.

The sink count $((m_1+m_2)^2+(m_1+m_2)-8)/2$ assumes that each "distinct and finite" constraint costs one
sink, except those that hold for free through $z$'s span and the sinks $\{e_2,p_1,z\}$, $\{e_3,w_1,z\}$. This
accounting is the part left as a sketch. With $m_1=m_2=2$ it reproduces a 6-sink network forcing $q\ge4$,
the second search hit.

## Verification

- Claims 2–4 were proved by hand (above) and confirmed by exhaustive enumeration over
  $q\in\{2,3,4,5,7,8\}$ (`verify_examples.py`, about 1 s).
- The rate-2 comparison values were read off Theorem 7.3 and its proof in C. Fragouli and E. Soljanin,
  *Network Coding Fundamentals* (Found. Trends Netw., 2007, §7.1.1). That theorem is the monograph form of
  the IEEE T-IT 2006 result.
- Claim 1 is a routine modelling lemma, checked by hand. No Lean formalisation. The catalog has no frozen
  statement (`lean_status: pending`). Encoding $\mathbb F_4$ and the 8-coefficient enumeration for
  $\mathcal N_6$ for kernel `decide` was out of budget. The finite facts are elementary (Claims 2–4 above).
- I did not re-verify the proofs in `2026-12-12-codex-new-r1-e.md`. Nothing here conflicts with them: its
  results are asymptotic in $N$ for bounded depth or a bounded number of mixing lines, while mine are exact
  constants at small $N$.

## Dead ends

- **Asymptotic constant.** Every gadget I analysed forces $q\ge M$ at a cost of $M^2/2+O(M)$ sinks. That is
  the rate-2 order $\sqrt{2N}$; only the lower-order terms differ.
  - Grid gadget (Claim 6): the free distinctness constraints amount to $O(1)$, while the side points that
    must be kept "finite and nonzero" cost about $M$ extra sinks.
  - $\mathcal N_6$ mechanism: it forbids, on a line $L$, points coming from different vertex pencils. The
    coincidences that would shrink the forbidden set are each excluded by a sink that is already present.
    In general, though, a cross-pencil coincidence $L\cap\ell(e_a,x_i)=L\cap\ell(e_b,x_j)$ is the condition
    that $L$ passes through $\ell(e_a,x_i)\cap\ell(e_b,x_j)$. That point is not a configuration point, so no
    sink can forbid it. The solver can therefore align the pencils.
- **The open extremal question this leaves.** Put $L:\ x+y+z=0$ (wlog by diagonal rescaling) and points
  $x_i=(1,s_i,t_i)$. The forbidden set on $L$, in the $y/x$ coordinate, is
  $F=S\cup(-1-T)\cup\{-1/(1+r):r\in R\}$, where $S=\{s_i\}$, $T=\{t_i\}$ and $R=\{t_i/s_i\}$.
  - Keeping $S,T,R$ each of size $k$ costs $3\binom k2$ sinks.
  - A bound $q\ge c\sqrt N$ with $c>\sqrt2$ would need $|F|\ge\sqrt3\,k$ in every admissible configuration.
  - Because $q\approx|F|$ and $k$ is proportional to $q$, sum–product estimates are vacuous in this regime.
  - Subfield-type configurations seem to allow large overlap. I could not decide it.
- **No route to $\omega(\sqrt N)$.** Constraints that would give a linear lower bound, such as $jx\ne0$ for
  $j\le M$ in the cyclic group $\mathbb F_q^*$, need forced incidences (von Staudt constructions). Network
  codes cannot impose these: every coding point is a free point of its parents' span, and sinks impose only
  non-incidences.
- Exhaustive search with 5 coding points over $q\le5$ was not run: about $1.5\times10^5$ circuits after
  symmetry, in pure Python. Doing so would test whether 7–10 sinks can already force $q\ge7$.

## References

- Prior attempt: `attempts/multicast-network-code-field-size/2026-12-12-codex-new-r1-e.md`
  ($O(N^{2/3})$ at bounded depth; $\Theta(\sqrt N)$ for boundedly many mixing lines). Not repeated and not
  contradicted here.
- C. Fragouli and E. Soljanin, *Network Coding Fundamentals*, Found. Trends Netw. 2(1), 2007, §7.1
  (Thm 7.3, the rate-2 formula; Thm 7.4, $q>N$ suffices). §7.1.2 poses the "larger alphabet for $h$
  sources" question and states the $O(\sqrt N)$ conjecture as open. Read via a course-hosted copy.
- C. Fragouli and E. Soljanin, "Information flow decomposition for network coding," IEEE Trans. Inf.
  Theory 52(3), 2006: the published rate-2 result and the binary sufficiency for two receivers.
- S. Jaggi et al., "Polynomial time algorithms for multicast network code construction," IEEE Trans. Inf.
  Theory 51(6), 2005: $q\ge N$ suffices.
- Q. T. Sun, X. Yin, Z. Li and K. Long, "Multicast network coding and field sizes," IEEE Trans. Inf. Theory
  61(11), 2015 (arXiv:1401.3075v2): $\Theta(\sqrt{|T|})$ lower-bound class with source dimension 3, and
  non-monotonicity in $q$. It concerns neither small-$N$ constants nor a comparison with rate 2.
- Novelty check:
  - Read the monograph §7.1 in full and the abstract and introduction of Sun et al. 2015.
  - Searched the web for: three-receiver binary insufficiency; rate-3 field size versus number of
    receivers; sublinear upper bounds; and recent (2024–26) work, including Zhou–Fu arXiv:2608.03209, which
    is on generalized combination networks and not relevant to the separation.
  - Found no statement that rate-3 networks with 3 (respectively 6) sinks need $\mathbb F_3$
    (respectively $\mathbb F_5$). The monograph's wording suggests no such examples were recorded there.
  - Small examples like $\mathcal N_3$ are simple enough that they may appear in theses or lecture notes I
    did not see. No priority claim beyond "not found".
- Problem-file note: the line "Small $N$. Sun et al. (2015) and Guang and Yeung refined bounds for small
  $N$" does not match what Sun et al. 2015 contains (field-size non-monotonicity and a $\Theta(\sqrt{|T|})$
  class). The small-$N$ separation above could be added to "What is known".
