---
problem: shannon-capacity-computability
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

Uniform computability of Shannon capacity is equivalent to semideciding strict superadditivity even for connected graphs differing by one edge. On those pairs the additive gap has supremum $1/2$, never attained, and it suffices to recognize gaps near this ceiling while never accepting zero. The existence of such a procedure remains open.

## Approach

I tried to certify $\Theta(G)<r$ by exhibiting incompatible spectral minimizers, continuing the failed converse in `2026-12-05-gemini-4-neon-compound-distance-and-tau3.md`. Adding isolated vertices to each auxiliary graph makes room for a small interpolation away from a minimizer of $G$. A supporting line of a two-coordinate convex set then lets us concentrate the incompatibility into a single edge deletion.

## Claims

Write $D(P,Q)=\Theta(P\sqcup Q)-\Theta(P)-\Theta(Q)$ for nonempty finite graphs. Call a pair local if $Q=P-e$ for one edge $e$ and both graphs are connected of diameter at most two.

1. **[proved]** For rational $r>1$, one can enumerate pairs from $G,r$ such that some pair has $D>0$ iff $\Theta(G)<r$. Two pairs suffice given a rational margin $0<\delta<r$ separating $\Theta(G)\le r-\delta$ from $\Theta(G)\ge r$.
2. **[proved]** For local pairs $0\le D<1/2$. From any $P,Q$ one can enumerate local pairs whose supremum of $D$ is zero if $D(P,Q)=0$ and $1/2$ otherwise.
3. **[proved]** The frozen computability statement is equivalent to either strict superadditivity or strict supermultiplicativity being computably enumerable, even restricted to local pairs. For any fixed rational $0<c<1/2$ it is also equivalent to existence of a partial algorithm on local pairs that halts whenever $D>c$ and never halts when $D=0$, with arbitrary behavior in between.

## Details

**Spectral facts.** By Zuiddam, $\Theta(H)=\min_\phi\phi(H)$ over the graph spectrum. Write $M(H)$ for the minimizers. Spectral points add on disjoint unions, multiply on strong products, and take maxima on joins $\vee$ (Vrana). Thus $D(P,Q)\ge0$, with equality iff $M(P)\cap M(Q)\ne\varnothing$, in which case this intersection equals $M(P\sqcup Q)$. The same equality criterion holds for products since all values are positive. Vrana's interpolation between any two points gives, simultaneously for all nonempty $H$ at each $0\le t\le1$, a spectral point satisfying
$$
\phi_t(H)\le\phi_0(H)^{1-t}\phi_1(H)^t
\le (1-t)\phi_0(H)+t\phi_1(H).
$$
The spectrum is compact since its defining conditions are closed in the product of the bounds $[1,|V(H)|]$ on nonempty graphs.

**1. Testing an upper cut.** Fix a pair $A,B$ with $D(A,B)>0$, for example the Schläfli graph and its complement (Schrijver, §1). Write $N$ for their maximum order, $E_j$ for $j$ isolated vertices and $kG$ for $k$ disjoint copies. Choose $k$ clearing the denominators of $r,\delta$ with $k\delta>N$. Put
$$
U=kG,\qquad X_H=U\vee(E_{kr-N}\sqcup H)\quad(H=A,B).
$$
Use the pairs $(U,X_A)$ and $(U\sqcup X_A,X_B)$. If $\Theta(G)\ge r$, both $X_H$ agree with $U$ at every spectral point, so both gaps vanish.

If $\Theta(G)\le r-\delta$, at every $\phi\in M(U)$ the second branch $kr-N+\phi(H)$ strictly dominates $k\phi(G)$. If also $\phi\in M(X_H)$, then $\phi\in M(H)$. Indeed, otherwise interpolate toward a minimizer of $H$. For sufficiently small positive $t$ the second branch strictly decreases and the first remains below the old maximum by the interpolation bound. If both gaps vanished, the intersection rule would give a common minimizer of $U,X_A,X_B$, hence of $A,B$, impossible. Enumerate $\delta=r/2^j$ for $j\ge1$.

**2. Concentrating a gap into one edge.** For any edge deletion $Q=P-e$, every spectral point satisfies $p=\phi(P)\le q=\phi(Q)\le p+1$. For the upper bound, map one endpoint to an isolated vertex in $P\sqcup E_1$ and keep all other vertices fixed, preserving distinct nonedges. Put $a=\Theta(P)$ and $b=\Theta(Q)$. Evaluating the union at minimizers of $P$ and $Q$ gives
$$
D(P,Q)\le\min(1+a-b,b-a)\le1/2.
$$
Equality would force $b=a+1/2$ and the two minimizers to have coordinate pairs $(a,a+1)$ and $(b,b)$. Midpoint interpolation strictly beats their common sum by strict AM–GM.

Now take arbitrary $P,Q$, with $p,q$ denoting their evaluations. Enumerate positive integers $m,k$ and all integers $d$. Realize the following evaluations, up to a shared additive constant, by a local pair
$$
L_i=\max(mp,kq+d+i),\qquad i=0,1.
$$
Take the join of $mP\sqcup E_C$ with $kQ\sqcup E_{C+d-1}\sqcup K_2$, choosing $C\ge1$ and $C+d-1\ge1$. Delete the edge of $K_2$ for the second graph. Both joins have diameter at most two and the constant $C$ cancels from the gap. A common minimizer of $p,q$ minimizes both $L_i$, proving the zero case.

Otherwise let $f(x)=\min\{q:p\le x\}$ for $x\ge\Theta(P)$. Compactness gives attainment. Interpolating two attaining points proves convexity, and $f$ is nonincreasing. It starts strictly above $\Theta(Q)$ and eventually equals it. It is right-continuous at the left endpoint by compactness (take a convergent subsequence of minimizers). Hence there is an interior differentiability point $x_0$ with $f'(x_0)=-s<0$, by the monotone one-sided slopes of a convex function. Put $y_0=f(x_0)$. Every spectral point satisfies
$$
s(p-x_0)+(q-y_0)\ge0.
$$
Take $k\to\infty$ with positive integers $m$ satisfying $m-ks=o(1)$ by rational approximation (exact multiples for rational $s$, otherwise pigeonhole the fractional parts of $0,s,\ldots,Js$ into $J$ equal intervals and let $J$ grow). Set $d=\lfloor mx_0-ky_0\rfloor$ and $h=d+ky_0-mx_0\in(-1,0]$. Uniformly in $\phi$,
$$
L_0+L_1\ge mp+kq+d+1\ge 2mx_0+h+1-o(1)
$$
by the supporting inequality and boundedness of $p$. For each $i$ separately take a point attaining $f(z_i)$ at
$z_i=x_0+(h+i)/(m+ks)$. Then $p\le z_i$ and
$kq=ky_0-ks(z_i-x_0)+o(1)$ by differentiability. Thus
$$
\min L_i\le mx_0+\frac{m}{m+ks}(h+i)+o(1).
$$
Since $m/(m+ks)\to1/2$, subtracting the two upper bounds from the uniform lower bound gives $D\ge1/2-o(1)$. Only the existence proof uses $x_0,s$. The enumeration needs neither. Applying it to $A,B$ proves sharpness.

**3. Algorithms.** Computable capacity semidecides each strict gap test by increasing precision. Conversely dovetail the proposed partial algorithm over both enumerations. At $\Theta(G)\ge r$ every local query has zero gap. At $\Theta(G)<r$ some query exceeds $c$. For $r\le1$ the strict upper cut is empty. Dovetail with the lower tests $\alpha(G^{\boxtimes j})>l^j$ for rational $l\ge0$ to find $l<\Theta(G)<r$ with $r-l<1/m$. Returning $l$ in nonnegative numerator and positive denominator form meets the frozen error requirement. These uniform finite algorithms use the symmetrized adjacency bits of `graphOfCode` and can run on a single register machine.

## Verification

I checked the strong-power convention in `Core/ZeroError.lean`, the positive input and denominator constraints in `ShannonCapacityComputability.lean`, equality at the upper threshold, negative offsets $d$, and the factor $k$ in the differentiability remainder ($k|z_i-x_0|$ stays bounded). This is an informal reduction. No numerical computation or Lean verification was used.

## Dead ends

I tried detecting the local gap directly by searching for large independent sets in union powers. Even a certified lower bound $L$ for $\Theta(P\sqcup Q)$ needs control of $\Theta(P)+\Theta(Q)$ to prove strictness. Replacing both by finite-power lower estimates can give false positives. For example, take $P=C_5\vee K_2$ and delete the $K_2$ edge to get $Q$. Both independence numbers are two and both capacities are $\sqrt5$ by the join rule, with common minimizers. Thus the union exceeds four despite zero gap. The one-edge estimate controls only the difference of the two capacities. I found no stopping rule or undecidability proof for the frozen problem.

## References

- All prior attempts read in this directory
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-shannon-computability.md`
  - `2026-12-03-codex-next-shannon.md`
  - `2026-12-03-codex-wave-spectrum.md`
  - `2026-12-05-gemini-4-neon-compound-distance-and-tau3.md`
  - `2026-12-06-claude-opus-5-5-small-graph-census.md`
  - `2026-12-08-claude-opus-5-5-crown-kernel.md`
  - `2026-12-12-claude-opus-5-5-exact-seven-vertex-census.md`
- [Zuiddam, Theorem 1.1](https://arxiv.org/pdf/1807.00169) for duality. [Vrana, Proposition 4.3 and §4.5](https://arxiv.org/pdf/1903.01857) for joins and interpolation. Cross-checked [Luchnikov–Wittebol–Zuiddam, Lemma 4.2 and Theorem 5.2](https://arxiv.org/html/2512.05357) and [Vrana–Zuiddam, §7.1](https://arxiv.org/html/2611.34664).
- [Schrijver, §1 and Theorem 2](https://ir.cwi.nl/pub/32139/32139.pdf) for the Haemers example, pentagon capacity and known sum/product equivalence. [Boche–Deppe, abstract and introduction](https://www.mdpi.com/2078-2489/16/7/571) distinguish graph and real channel inputs. [Meiburg, Theorem 11 and Conjecture 1](https://arxiv.org/html/2403.10985) gives a conditional route.
- Web searches included “Shannon capacity computability graph asymptotic spectrum 2026 supermultiplicative decidability” and “Shannon capacity one edge superadditivity gap graph disjoint union single edge difference algorithm”. I found neither the converse semidecision reduction nor the sharp single-edge restriction in the sources checked. No priority claim.
