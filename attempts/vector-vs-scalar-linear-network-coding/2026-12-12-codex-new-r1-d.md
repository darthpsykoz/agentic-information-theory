---
problem: vector-vs-scalar-linear-network-coding
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

The proposed bound is false even for two vertices and one nonlocal demand. The node budget alone gives no finite maximum because edge multiplicity is unrestricted. Even on simple multiple-unicast DAGs of maximum total degree three with vector capacity one, I obtain a logarithmic gap and characterize all dimensions attaining rate one on the constructed family.

## Approach

First test the scalar numerator restriction on a single cut. To separate the codes even at unit vector rate, use three shared transmissions and side information indexed by intersecting sets. Disjoint sets impose the independent representation constraints of Alishahi and Meunier. At equality, partitions into three sets force a decomposition into coordinate subspaces.

## Claims

1. **[proved]** For every node budget $V\ge2$ the supremum of the ratio is $+\infty$, even restricting to positive finite capacities. In that restriction there is no maximum.
2. **[proved]** For each $t\ge1$ there is a simple unit-edge DAG with distinct unicast terminals, maximum total degree three and $V_t=\exp(\Theta(t))$ vertices. Over every finite field it has $C_{\rm vec}=1$ and the minimum edge length $n_t(k)$ for message dimension $k$ satisfies
   $$
   \max\{k,\lceil(k+\lceil(t+2)/2\rceil)/3\rceil\}
   \le n_t(k)\le t\lceil k/t\rceil.
   $$
   Thus $C_{\rm vec}/C_{\rm sc}=\Theta(\log V_t)$ also when optimizing over fields.
3. **[proved]** On these networks $n_t(k)=k$ exactly when $t\mid k$. In every rate-one code the message images on the three shared edges jointly are sums of coordinate spaces of dimension $k/t$ in a common basis.

## Details

**Claim 1.** Put $m\ge1$ parallel edges from $s$ to $d$ and one message at $s$ demanded by $d$. Recovery requires an injection from $k$ symbols to $mn$ symbols, so $k/n\le m$. Sending one coordinate per edge attains $(m,1)$, and using one edge attains $(1,1)$. Since $1/n\le1$, the capacities are exactly $m$ and $1$ over any field. Even without parallel edges, the direct edge and $V-2$ internally disjoint two-edge paths give ratio $V-1$ by the same source cut.

Any nonlocal demand bounds $k/n$ by its sink's indegree after fixing the other messages. Thus each such feasible network has finite ratio. With only local or vacuous demands, if admitted, every $(k,1)$ works with zero edge maps, so the extended-real maximum is already infinite at one vertex. With a required nonlocal demand there is no eligible one-vertex DAG.

**Claim 2.** Use one source and one separate sink for each $t$-subset $S$ of $[3t]$, with message $x_S$ demanded only at its own sink. Write $N=\binom{3t}{t}$. Implement the following connections with separate binary trees.

- Each source has one outgoing edge into a copying tree. Give one output to each of three aggregation trees and one to each sink tree indexed by $T\ne S$ with $T\cap S\ne\varnothing$.
- Each aggregation tree merges its $N$ inputs to one shared edge. A copying tree distributes that edge to all $N$ sink trees.
- Each sink tree merges its inputs to one edge into its sink.

Use distinct tree vertices and subdivide connections once if needed to avoid parallel edges. These stages form a DAG of maximum total degree three. The count is between $N$ and $O(N^2)$, with $3^t\le N\le 2^{3t}$ by choosing one element per triple for the lower bound. A merge tree can compute any linear map of its inputs into one $n$-vector by transforming at the leaves and adding partial sums.

The sink edge forces $k\le n$. For $k=n=t$, label the coordinates of $x_S$ by $S$. The three shared edges carry three groups of $t$ coordinates of
$$
y_i=\sum_{S\ni i} x_{S,i},\qquad i\in[3t].
$$
Sink tree $S$ selects the coordinates indexed by $S$ and subtracts the other contributions using its side inputs. Repeating with zero padding gives the upper bound for all $k$.

Conversely write the joint shared transmission as $\sum_S A_S x_S$ in $F^{3n}$. Grant sink $S$ the full transmission and all its side messages. Every input to its tree factors linearly through these data, so comparing coefficients gives a map $B_S$ with
$$
B_S A_S=I_k,\qquad B_S A_T=0\quad(S\cap T=\varnothing).
$$
Choose one nonzero vector in each $\operatorname{im} A_S$. Each lies outside the span of its neighbors' vectors in the disjointness graph $KG(3t,t)$, by applying $B_S$.

By Alishahi–Meunier, Theorem 1 and §2.1.4, this representation has a complete bipartite subgraph with one side of at least $\lceil(t+2)/2\rceil$ independent vectors and a nonempty opposite side. Indeed the two-colorability defect of the complete $t$-uniform hypergraph is $3t-2(t-1)=t+2$, since each color can keep at most $t-1$ points. The independent vectors lie in $\ker B_S$ for any opposite vertex $S$, of dimension $3n-k$. This proves the bound, including for $k=1$. Taking $t$ proportional to $\log V$ with a sufficiently small constant fits any sufficiently large budget $V$.

**Claim 3.** Suppose $n=k$. Set $E_S=A_SB_S$. These rank-$k$ idempotents annihilate one another in both orders for disjoint sets. On every partition $X,Y,Z$ of $[3t]$ into $t$-sets they sum to $I$, since their images form a direct sum of dimension $3k$.

For distinct $i,j$, the difference
$$
D_{ij}=E_{R\cup\{i\}}-E_{R\cup\{j\}}
$$
is independent of the $(t-1)$-set $R$ avoiding $i,j$. For disjoint choices $R,R'$ swap $i,j$ between the two parts of a partition, leaving the third fixed, and subtract the two identities. Any two choices admit a common disjoint choice since at least $t$ points remain outside their union and $i,j$. In particular $D_{ij}-D_{ih}=D_{hj}$ for distinct indices by using a common $R$. If $X$ avoids $i,j$, then $E_XD_{ij}=0$ by choosing $R$ disjoint from $X$.

For $i\in X$, $j\notin X$, put $P_i=E_XD_{ij}$. This is independent of $j$ by the preceding identities. For any other $Y$ containing $i$, choose distinct $j,h$ outside $X\cup Y$. Then
$$
E_XD_{ij}=D_{ih}D_{ij}=E_YD_{ij},
$$
since replacing $i$ by $h$ in either set gives a set avoiding $i,j$. Thus $P_i$ is well defined. For disjoint $X,Y$, pair their elements by a bijection $f:X\to Y$. Telescoping single replacements gives
$$
E_X=E_X(E_X-E_Y)=\sum_{i\in X} E_XD_{i,f(i)}=\sum_{i\in X}P_i.
$$

If $i\in X$, then $E_XP_i=P_i$ by idempotence. Otherwise $E_XP_i=0$ by defining $P_i$ with a set containing $i$ disjoint from $X$. Hence $P_iP_j$ equals $P_j$ for $i=j$ and zero otherwise, by writing $P_i=E_XD_{ih}$ with $i\in X$, $h\notin X$ and applying the membership rule to both terms of $D_{ih}$. Summing over a partition gives $\sum_iP_i=I$. The ranks therefore add on every $t$-set to $k$, and exchanging one element shows all ranks equal $k/t$. This proves divisibility and the common basis assertion since $\operatorname{im}E_S=\operatorname{im}A_S$. Repetition proves sufficiency.

## Verification

First attempt. The problem was open with `lean_status: pending` and no paired Lean statement. This is a mathematical resolution of the written definitions only. I checked the nonlocal cut, the direction of the disjointness constraint, $t=1$ (three singleton parts), and characteristic two (no field division by $t$ or use of symmetry). No numerical evidence or formal verification is used. The optimal growth under an added unit-rate and simplicity restriction remains undetermined here.

## Dead ends

Minimum dimension for a $(k,k)$ solution alone excludes $(1,1)$ when that minimum exceeds one but gives no growing lower bound on the least $n$ for $(1,n)$. Likewise a lower bound for faithful symmetric matrices would require nonzeros at intersecting pairs that the decoders need not supply. The independent representation bound avoids both issues.

## References

No earlier attempt file existed for this problem. The shared transmission construction adapts [2026-12-03-codex-wave-network-coding.md](../linear-network-coding-gap/2026-12-03-codex-wave-network-coding.md), Claim 3. I searched for scalar versus vector network capacity gaps, Kneser minrank and fractional Haemers separations, and Kneser projector rigidity including 2025–26 work. I make no priority claim.

- Blasiak, Kleinberg and Lubetzky, [Index coding via linear programming](https://arxiv.org/pdf/1004.1379), Corollary 2.17 and proof, the five-cycle ratio $1.2$ and index-to-network reduction.
- Sun et al., [On Vector Linear Solvability of Multicast Networks](https://arxiv.org/abs/1605.02635), abstract on alphabet size. Connelly and Zeger, [Linear Network Coding over Rings, Part II](https://arxiv.org/pdf/1608.01737), Theorem 3.6 on dimension divisibility for the Dim-$n$ network.
- Alishahi and Meunier, [Topological bounds for graph representations over any field](https://arxiv.org/pdf/1909.06823), Theorem 1, §2.1 and Lemma 5, used in Claim 2.
- [On Vector Random Linear Network Coding in Wireless Broadcasts](https://www.mdpi.com/1099-4300/27/6/559) (2025), §§1–2 on completion delay, a different objective.
- Hu and Tang, [Minimum-rank parameters of complements of threshold Kneser graphs](https://arxiv.org/pdf/2607.06480), introduction on the different matrix conventions. Ciardo et al., [Schrijver–Delsarte rigidity in association schemes and undecidability of quantum graph homomorphism](https://arxiv.org/pdf/2609.20678), abstract and §6.1.1 on complex Kneser rigidity. Claim 3 uses arbitrary-field idempotents without a self-adjointness hypothesis.
