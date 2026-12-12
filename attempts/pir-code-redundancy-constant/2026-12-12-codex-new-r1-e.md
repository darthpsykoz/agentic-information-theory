---
problem: pir-code-redundancy-constant
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $r_{\mathrm{PIR}}(s,5)\le\sqrt{6s}+O(s^{1/4})$ for every dimension by lifting ternary affine lines and using one global parity. The constant $\sqrt6$ is sharp when each bit has three single-parity recoveries among its four alternatives to systematic readout. For unrestricted matrices the gap from $\sqrt2$ remains, as does existence of the limit.

## Approach

I first tried to extend the optimal three-server complete-graph construction with a few extra checks. Keeping both endpoint recoveries forces a growing number of extra checks (Claim 3). Instead, I use Lin and Rosnes's property $S_5$ and turn its last condition into a graph coloring problem. Lifting each point to an odd number of copies fills the gaps between powers of three.

## Claims

1. **[proved]** For $q=3^d$, $d\ge1$, and any positive odd $m$, every $1\le s\le q(q-1)m^2/6$ admits a systematic binary five-server PIR code of redundancy $qm+1$. In particular the unrestricted limsup is at most $\sqrt6$.
2. **[proved]** Among systematic codes admitting, for each bit, five disjoint recoveries consisting of its singleton and four others, at least three of which use exactly one parity coordinate each, the minimum redundancy divided by $\sqrt s$ tends to $\sqrt6$.
3. **[proved]** If data are the edges of a simple graph of maximum degree $\Delta$, and the singleton and both endpoint star recoveries are retained, the number $h$ of additional binary linear parity symbols satisfies $\binom h2\ge\Delta$.

## Details

**Claim 1.** Use vertices $(v,a)\in\mathbb F_3^d\times\mathbb Z/m\mathbb Z$. Take triples whose first coordinates form an affine line of three distinct points and whose second coordinates sum to zero. A pair with distinct first coordinates determines the third vertex uniquely, and pairs in the same fiber never occur. There are $q(q-1)/6$ lines, each with $m^2$ lifts. Keep any $s$ triples. Store their bits $x_U$, the XOR $p_w$ of bits incident to each vertex $w$, and the XOR $g$ of all data.

For target $T$, take its singleton and, for each $w\in T$, take $p_w$ together with the other bits incident to $w$. No two triples share a pair, so these four recoveries are disjoint. Form a graph outside $T$ with edge $U\setminus T$ for each other triple $U$ meeting $T$. We need a set $C$ containing one endpoint of each edge.

Write the projected line of $T$ as $b+D$ with $D$ one-dimensional. Color vertices off this line by their nonzero class $v-b+D$ in the quotient, giving opposite colors to opposite classes. If $U$ meets $T$ and projects to a different line, its two remaining projections lie off $b+D$ and have opposite classes since the three projections sum to zero and $3b=0$.

Over the line itself, write $(v,a_v)$ for the target vertex above $v$. Color the other vertices by the nonzero difference $a-a_v$, again giving opposite colors to opposite differences. For another lift meeting $T$ the two remaining differences sum to zero. Odd $m$ excludes nonzero self-opposites, and for $m=1$ this part is empty. Thus either color class works as $C$.

The fifth recovery reads $g$, all $p_w$ for $w\in C$, and each $x_U$ with $U\cap T=\varnothing$ and $|U\cap C|$ even. Before those last systematic reads, the coefficient of $x_U$ is $1+|U\cap C|\pmod 2$. This keeps the target, cancels all its neighbors, and leaves exactly the indicated disjoint triples to cancel. No earlier read is reused.

For large $s$ choose $s^{1/4}\le q<3s^{1/4}$ and take the least odd integer $m\ge\sqrt{6s/(q(q-1))}$. Then
$$
qm+1\le\sqrt{6s}\sqrt{q/(q-1)}+2q+1
=\sqrt{6s}+O(s^{1/4}).
$$

**Claim 2.** Each of the three parity columns must contain the requested bit, and every other bit it contains must be read systematically to cancel it. Thus any two of these columns intersect in exactly the requested row. Their three unordered pairs cannot be used for another bit. Consequently $3s\le\binom r2$, matching Claim 1 to leading order. The same constant holds within property $S_5$, since the construction meets all four conditions of Lin and Rosnes's Definition 4.

**Claim 3.** Fix a vertex $u$ of degree $\Delta$. Write $z_w\in\mathbb F_2^h$ for the extra parity coefficients of edge $uw$. For target $uv$, the last two recoveries use disjoint subsets of the extra parities, giving linear forms $L,M$ with disjoint variable sets. Both take value one on $z_v$ since neither endpoint parity nor the target singleton is available. On $z_w$ for $w\ne v$, a value one must be canceled by reading the star parity of $w$, as $uw$ and the star of $u$ are already used. Both recoveries cannot do that. Thus $LM$ evaluates to the unit vector at $v$ on this list. Varying $v$ forces the squarefree quadratic space of dimension $\binom h2$ to have evaluation rank $\Delta$.

## Verification

The problem is open with `lean_status: pending`. There is no frozen statement to check. I used the binary span formulation in the problem file. This is the first attempt. The related `../batch-codes-optimal-redundancy/2026-12-03-codex-wave-batch.md` uses squarefree polynomials for simultaneous requests. Claim 3 only uses repeated requests for a single edge.

I independently checked the count and bipartiteness for every target in four small full designs by the following Python code. It passed and does not certify the asymptotic claim.

```python
from itertools import product, combinations
for d, m in [(1, 1), (2, 1), (1, 5), (2, 5)]:
    V = list(product(product(range(3), repeat=d), range(m)))
    B = [set(t) for t in combinations(V, 3)
         if len({v for v, a in t}) == 3 and sum(a for v, a in t) % m == 0
         and all(sum(c) % 3 == 0 for c in zip(*(v for v, a in t)))]
    assert len(B) == 3**d * (3**d - 1) * m**2 // 6
    for T in B:
        adj = {u: [] for u in set(V) - T}
        for U in B:
            if T != U and T & U:
                a, b = U - T
                adj[a].append(b)
                adj[b].append(a)
        color = {}
        for u in adj:
            if u in color:
                continue
            color[u] = 0
            todo = [u]
            while todo:
                a = todo.pop()
                for b in adj[a]:
                    if b not in color:
                        color[b] = 1 - color[a]
                        todo.append(b)
                    assert color[b] != color[a]
```

## Dead ends

For the complete graph Claim 3 rules out bounded extra redundancy but still permits $h=o(\sqrt s)$. In the general converse, even for systematic matrices a recovery can combine several parities, canceling overlaps before reading data. Counting pairs of individual parity columns then fails. The squarefree product argument for three recoveries gives only one independent output per target, since different pairs can represent the same bit.

## References

Searches included “5-server PIR codes” with “Steiner” and “property S5”, “5-PIR codes” with “packing designs”, and “2026 PIR codes redundancy asymptotically optimal fixed k”. I found no matching lifted family in the sources checked. The comparison is with the explicit four-point packing bound $\sqrt{12}$ and the finite $S_5$ constructions below. I make no exhaustive priority claim.

- S. Rao and A. Vardy, [Lower Bound on the Redundancy of PIR Codes](https://arxiv.org/pdf/1605.01869), Theorem 3 and the complete-graph construction following it.
- A. Vardy and E. Yaakobi, [Private Information Retrieval Without Storage Overhead](https://yaakobi.net.technion.ac.il/files/2024/02/84_Coded_PIR_JSAIT23.pdf), Theorem 5, (27), and Theorem 7. Four-point blocks use six pairs per bit.
- H.-Y. Lin and E. Rosnes, [Lengthening and Extending Binary Private Information Retrieval Codes](https://arxiv.org/pdf/1707.03495), Definition 4, Lemma 3, Theorem 2 and Section V. Their family supplies the recovery criterion.
- H. D. L. Hollmann and U. Luhaäär, [Optimal possibly nonlinear 3-PIR codes of small size](https://arxiv.org/pdf/2208.14552), Theorems 8–9 and Example 10 on four-point packings.
- A. Boruchovsky, A. Gruica, J. Niemann and E. Yaakobi, [Serving Every Symbol](https://arxiv.org/pdf/2601.04041), introduction and Section 2 on the all-symbol variant and known small-server bounds.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
