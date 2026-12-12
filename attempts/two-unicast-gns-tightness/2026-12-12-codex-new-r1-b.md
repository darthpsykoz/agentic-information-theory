---
problem: two-unicast-gns-tightness
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

The stated equality is false. Kamath, Tse and Anantharam already gave the counterexample in 2011. I derive the exact capacity region of a weighted family based on their Crossfire construction and the optimal joint success exponent inside its GNS region under fixed edge budgets.

## Approach

Section III of the NetCod paper defines exactly the two alternative cross-path deletions and the individual and sum constraints in the question. Section IV-C disproves universal tightness. The later four-author paper treats vanishing error. I use an explicit DAG below so the proof needs no diagram. Conditioning on successful decoding lets the same entropy argument handle both capacity and exponentially rare success.

## Claims

1. **[proved]** With all edges below of unit capacity, GNS admits $(1,2)$ but every achievable pair satisfies $R_1+2R_2\le4$. This is the known separation.
2. **[proved]** For the five-parameter family below, intersecting GNS with one weighted half-space gives the entire capacity region. Binary vector codes achieve every rational point with zero error.
3. **[proved]** For rational rates $(x,y)$ inside GNS and fixed edge alphabet sizes at most $2^{nc_e}$, the optimal joint success probability at all common denominator multiples $n$ (including the reduced rates specified below) is $2^{-n[x+2y-T]_+/2}$, where $[z]_+=\max(z,0)$.

## Details

**Graph and cuts (Claims 1–2).** Take positive rational $a,p,q,r,d$. The five distinguished edges, with transcript and capacity, are

| Edge | Transcript | Capacity |
|---|---|---|
| $s_1\to h$ | $F$ | $a$ |
| $w\to u$ | $U$ | $p$ |
| $s_2\to v$ | $V$ | $q$ |
| $z\to t_2$ | $C$ | $r$ |
| $k\to j$ | $D$ | $d$ |

The remaining edges all have capacity $L=\max(a,p,q,r,d)$. A list on the right denotes separate edges.
$$
h\to w,z,k,\qquad s_2\to w,\qquad u\to t_1,z,\qquad
v\to t_1,k,\qquad j\to t_1,t_2 .
$$
This is acyclic. Write $P=p+d$, $Y=\min(p,r)+\min(q,d)$, $S=P+\min(q,r)$ and $T=P+q+r$. For $x=R_1,y=R_2$ the GNS region is exactly
$$
x,y\ge0,\qquad x\le\min(a,P),\qquad y\le Y,\qquad x+y\le S.
$$
Indeed every auxiliary edge can be replaced in a cut by a distinguished edge on every terminal path using it, at no greater cost. Use $F$ for edges leaving $h$, $U$ for $s_2\to w$ and edges leaving $u$, and $V,D$ for edges leaving $v,j$ respectively. The two individual path families then require hitting $FU,FD$ and $UC,VD$ respectively (juxtaposition denotes successive distinguished edges). A GNS cut containing $F$ costs at least $a+Y$, attained by cutting the cheaper edge on each second-session path as well. Without $F$ it must contain $U,D$, leaving the cross paths through $V$ and $FC$. Cutting either $V$ or $C$ completes it. Thus the minimum is $\min(a+Y,S)$.

**Weighted converse (Claims 1–3).** Fix all random coins independently of the messages and consider any distribution on pairs $(A,B)=(W_1,W_2)$ where both decoders succeed. Then $V$ depends only on $B$, $D$ on $(A,V)$ and $C$ on $(A,U)$. From $(U,V,D)$ one recovers $A$ by simulating $t_1$, then $C$, then $B$ by simulating $t_2$. In bits,
$$
\begin{aligned}
H(A,B)&\le H(U,V)+H(D\mid V),\\
H(D\mid V)&=H(D\mid B)+I(D;B\mid V)\\
&\le H(D\mid B)+I(A;B\mid V)\le H(D\mid B)+I(A;B).
\end{aligned}
$$
The last step uses $V=f(B)$. Since $B$ is decoded from $(C,D)$, $H(D\mid B)+H(B)\le H(C,D)$. Consequently
$$
H(A,B)+H(B\mid A)\le H(U,V)+H(C,D).
$$

For independent uniform messages of sizes $M_1,M_2$, condition on joint success for this coin realization, of probability $b>0$. The successful pairs are uniform on a set of size $bM_1M_2$. Hence the left side is at least $\log_2(M_1M_2^2)+2\log_2 b$. Fixed budgets bound the right side by $nT$, proving the upper bound in Claim 3 even after averaging over coins.

For average budgets multiply by $b$ and average over coins, counting zero success as zero contribution. Each weighted conditional edge entropy is bounded on average by its unconditional entropy, since conditioning on the coins and success indicator reduces entropy on average. Thus with $\bar b$ the overall success probability,
$$
\bar b\log_2(M_1M_2^2)-O(1)\le nT+O(\log(n+1)).
$$
Here $b\log b$ is bounded, and a binary block transcript of expected length at most $nc_e$ has entropy at most $nc_e+O(\log(n+1))$ by conditioning on length (the geometric law maximizes entropy at fixed mean). As $\bar b\to1$ this gives $x+2y\le T$, preserved by closure. At unit capacities $P=Y=2,S=3,T=4$, proving Claim 1.

The same averaging proves the ordinary cuts in this block model. On success a GNS cut transcript recovers both messages by first simulating the sink isolated from both sources, then using its decoded message to simulate the other sink. A single-session cut recovers its message given the other, so its entropy bounds the corresponding conditional entropy. These yield the sum and individual bounds above as $\bar b\to1$.

**Matching code (Claim 2).** Choose rational $y=m+l$ with $0\le m\le\min(p,r)$ and $0\le l\le\min(q,d)$, possible for $y\le Y$. Route disjoint parts of $B$ at rates $m,l$ via $UC,VD$ respectively. Copy $U,V,D$ to $t_1$ and supply $A$ through $F$ to $w,z,k$. The unused $U,D$ slots give $P-y$ direct slots for $A$. Two further disjoint operations are possible.

- On $\min(m,q-l)$ of the first stream, XOR fresh $A$ bits into $U$. Node $z$ removes them before $C$. Send the corresponding original $B$ bits on spare $V$ slots to let $t_1$ remove them.
- On $\min(l,r-m)$ of the second stream, XOR fresh $A$ bits into $D$ at $k$. The first sink already has the relevant $B$ bits from $V$. Node $z$ sends the matching $A$ bits on spare $C$ slots so $t_2$ can undo the XOR.

The available first-message rate before the trunk constraint is
$$
P-y+\min(m,q-l)+\min(l,r-m)
=P-(y-q)_+-(y-r)_+=\min(P,S-y,T-2y).
$$
Use only the requested $x\le a$ slots, filling unused positions with zeros. Clearing denominators implements this exactly. Rational points are dense in this rational polytope.

**Success probability (Claim 3).** Put $\delta=[x+2y-T]_+/2$. Since $x\le P$, $0\le\delta\le y$. The point $(x,y-\delta)$ satisfies Claim 2. Transmit that much, omitting $n\delta$ second-message bits which $t_2$ guesses as zeros. This attains the converse whenever $n$ clears capacities, rates and $\delta$ (choose $m=\min(y-\delta,p,r)$ for the reduced code). Rounding the reduced code down to a preceding such block length and guessing the extra bits costs only a bounded factor, giving the same exponent asymptotically.

## Verification

First attempt. The directory was absent, the problem was open with `lean_status: pending`, and no paired frozen Lean statement exists. This is a mathematical disproof only. I checked both cut orientations and the cases $y=0,Y$ and $q=r$ in the slot formula. At unit capacities and $(1,2)$ the code sends $(1,3/2)$ and guesses half a bit per use, giving exactly $2^{-n/2}$ for even $n$. No numerical inference is used.

## Dead ends

Using independence after conditioning on success would invalidate the exponent proof. The $I(A;B)$ penalty above accounts for the induced dependence. In the four-author preprint, the line immediately after (26) drops the coefficient two, and (23) needs a residual Fano term for vanishing error. The successful-set argument bypasses both issues. The exact exponent uses fixed budgets. A general capacity formula for arbitrary two-unicast DAGs remains outside this result.

## References

- No prior attempt for this ID. Related reachability argument in `attempts/network-coding-zero-error-vs-vanishing-error/2026-12-03-codex-attack-edge-removal.md`, Claim 3.
- Kamath, Tse and Anantharam, [Generalized Network Sharing Outer Bound and the Two-Unicast Problem](https://web.eng.ucsd.edu/~sukamath/GNS_Kamath_Tse_Anantharam.pdf), NetCod 2011, §§II–III and IV-C, Fig. 5, zero-error formulation.
- Kamath, Anantharam, Tse and Wang, [The two-unicast problem](https://arxiv.org/pdf/1506.01105), §III-C, Fig. 3 and (11)–(26), vanishing error.
- Also checked [two-unicast-Z](https://arxiv.org/pdf/1705.02704), §VII, Theorem 7.1 (receiver side information), and [Kosut and Kliewer](https://arxiv.org/abs/1706.08172), abstract and introduction (general exponential converse framework). The [2026 Langberg–Médard preprint](https://arxiv.org/abs/2610.33655), abstract, concerns undirected routing after directed all-message decoding.
- Searched “two-unicast GNS bound not tight”, “Crossfire network weighted capacities”, “two-unicast GNS 2025 2026” and “strong converse two-unicast GNS exponential success probability”. The Crossfire sources give the unit separation. I did not find this weighted slot formula or exact success probability in the material checked. No priority claim.
