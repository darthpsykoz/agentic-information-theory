---
problem: extremal-self-dual-72-code
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For a hypothetical extremal binary self-dual code of length 72, I get
$T_4\le 7\,782\,664\,851\,072$, reducing the width of the previous fourth-moment
interval by over 34%. The key is an exact count of paths of length two
in the graphs on minimum words through six coordinates. The new interval
still leaves existence open.

## Approach

I tried to contradict the lower bound on the number of additive quadruples
of minimum words. The two earlier attempts reached the limits of a set
of moment constraints. I use a local identity of Shnoudi on seven coordinates
twice, first inside each block to compute a graph statistic, then across
all seven-sets to bound it.

Assume $C$ is Type II with parameters $[72,36,16]$. Let $B$ be its
weight-16 supports (blocks), and identify binary addition with symmetric
difference. Write
$$
r(x)=|B\cap(x+B)|,\qquad T_4=\sum_{x\in C\setminus\{0\}}r(x)^2.
$$
Use the standard enumerator and Assmus–Mattson design parameters
(Shnoudi §§4–5). There are $A=249849$ blocks forming a $5$-$(72,16,78)$
design. Distinct blocks meet in $0,2,4,6,8$ coordinates by self-orthogonality
and distance. Each block meets 34496 others in six points and 2310 in eight.
Let $E=2310A=577151190$ count ordered pairs meeting in eight.

For a six-set $Q$ write $m_Q$ for its number of containing blocks. Make
these blocks the vertices of $G_Q$, with adjacency for intersection eight.
Write $k_{Q,b}$ for the degree of $b$ and $h_Q=\sum_b k_{Q,b}$.
For a seven-set $S$ write $l_S$ for its number of containing blocks.
Use $(x)_j$ for falling factorials and $L_j=\sum_S(l_S)_j$.

## Claims

1. **[proved]** The total number of ordered paths with distinct endpoints is
   $$W=\sum_Q\sum_{b\supset Q}(k_{Q,b})_2
     =296E+\frac{11}{2}L_3-\frac12\sum_Q m_Q^2(m_Q-8).$$
2. **[proved]** Every such code satisfies
   $$7\,629\,528\,979\,440\le T_4\le 7\,782\,664\,851\,072.$$
   The lower endpoint is from `2026-12-12-codex-new-r1-h.md`. The upper
   endpoint uses a finite rational certificate below.

## Details

### Claim 1. Computing the path count

Shnoudi's Theorem 56 gives
$$\sum_{Q\subset S,\ |Q|=6}m_Q=78+6l_S. \tag{1}$$
For a check, expand $\sum_{b\in B}(-1)^{|b\cap S|}$ by inclusion and
exclusion. The design fixes the terms through degree five, giving
$-3915+64\sum_{Q\subset S}m_Q-128l_S$. On the other hand the odd-coset
formula in Claim 1 of `2026-12-12-codex-new-r1-h.md` gives
$1077+256l_S$, since the unique leader has weight seven and its
weight-nine companions are exactly the remainders of the containing blocks.

Fix $b\in B$ and work inside its 16 points. Let $m,k$ denote the columns
indexed by its six-subsets with entries $m_Q,k_{Q,b}$. Let $D$ sum
a column over six-sets containing each five-set, and $U$ sum it over
six-sets contained in each seven-set. Then
$$D(3m-2k-24\mathbf1)=0.$$
Indeed, at a five-set $T\subset b$, let $g$ count the other containing
blocks meeting $b$ in eight points. Then $Dm$ there is
$11+(77-g)+3g=88+2g$, and $Dk=3g$.

By (1), $U^\top U m=840\mathbf1+12k$. Each $Q$ has ten extensions
inside $b$, and the sum of their $l_S$ is $10+2k_{Q,b}$.
Since $U^\top U-D^\top D=4I$ (same off-diagonals and diagonals ten
and six), $m-3k=210\mathbf1-D^\top Dm/4$ belongs to the row space
of $D$. The constant column belongs to this space since $D^\top\mathbf1=6\mathbf1$.
Taking the inner product with the kernel vector above yields
$$\sum_{Q\subset b}(3m_Q-2k_{Q,b}-24)(m_Q-3k_{Q,b})=0.$$
Expanding and summing over $b$ gives
$$W=\frac16\sum_Q(11m_Q-78)h_Q-\frac12\sum_Q m_Q^2(m_Q-8).$$

Each ordered eight-intersection pair gives 28 common six-sets and eight
common seven-sets. Thus $\sum h_Q=28E$, $L_2=8E$, and
$\sum_{S\supset Q}(l_S)_2=2h_Q$. Multiplying (1) by $(l_S)_2$ and
summing gives $\sum m_Q h_Q=360E+3L_3$, proving Claim 1.

### Claim 2. Triangles and multiplicities

Let $N_t$ count ordered triples of blocks meeting pairwise in eight
points with $t$ points common to all three. Claim 1 of
`2026-12-12-codex-new-r1-h.md` yields
$$T_4=7\,569\,175\,455\,000+N_6+7N_7+33N_8.$$
The total ordered triangle count in the $G_Q$ is $N_6+7N_7+28N_8$,
at most $W$. For a fixed $S$ the remainders of its $l_S$ blocks are
nine-sets meeting pairwise in one point. Each outside point occurs
at most six times. Indeed, seven blocks through an eight-set would
have disjoint outside halves and their sum would have weight 64,
impossible since $\mathbf1\in C$ and the distance is 16. Hence
$9l_S\le 65\cdot6$ and $l_S\le43$. For each ordered pair through $S$
there are at most $\min(4,l_S-2)$ further blocks through its intersection.
This counts every triple with common intersection eight at eight choices of $S$, so
$$8N_8\le\sum_S (l_S)_2\min(4,l_S-2).$$
Consequently
$$
T_4\le7\,569\,175\,455\,000+296E+\sum_{Q\subset S}F(m_Q,l_S),
$$
where each flag is a six-set in a seven-set, and
$$
F(m,l)=\frac{(l)_2[44(l-2)+5\min(4,l-2)]}{56}
-\frac{m^2(m-8)}{132}.
$$
Here each $S$ occurs seven times and each $Q$ occurs 66 times.

### Four constraints at a six-set

Fix $Q$, write $m=m_Q\le78$ by the design, and let $l$ range over
the 66 values $l_{Q\cup\{i\}}$. The following four functions have
sum zero for the first and nonpositive sum for the others. Use
$x_+=\max(x,0)$.
$$
\begin{aligned}
P_1&=l-10m/66,\\
P_2&=(l)_2-2m(m-1)/66,\\
P_3&=(2l-m-6)_+-(m-6)_+/66,\\
P_4&=\tfrac14(l-l^2/\max(1,m)-8)^2
       +[16(m-67)-m(m-1)]/66+(l)_2/2.
\end{aligned}
$$
The first two follow from counting the ten outside points of each
block and from $\sum(l)_2=2h_Q\le2m(m-1)$. For the third, any two
distinct extensions have multiplicities summing to at most $m+6$
by the eight-set cap. At most one positive part contributes, and $l\le m$.

For the fourth let $X$ be the $m\times66$ matrix of the outside
ten-sets, and let $H$ be the adjacency matrix for disjoint outside
sets. Then $XX^\top=8I+2J-2H$ with $J$ all ones. For $m>0$ put
$P=I-J/m$. With Frobenius norm, the nonzero squared singular values
of $PX$ give
$$
\begin{aligned}
\sum_l (l-l^2/m-8)^2
&\le\|X^\top P X-8I_{66}\|_F^2\\
&=\|PXX^\top P-8P\|_F^2+64(67-m)\\
&\le4[m(m-1)-h_Q]+64(67-m).
\end{aligned}
$$
The first line keeps the diagonal, the middle line compares dimensions
66 and $m-1$, and the last uses $\|PHP\|_F\le\|H\|_F$.
This proves the fourth constraint. At $m=0$ its sum is $-16$ directly.

### Certificate for the sum over flags

The [checker](code/verify_six_set_bound.py) specifies rational coefficients
$a,b,c,d$ and rows $(u_m,v_m,w_m,z_m)$ for $0\le m\le78$, with
$v_m,w_m,z_m\ge0$. Put
$$
M(m,l)=\frac{a+bm+cm^2}{66}+\frac{d(l)_2}{2}
+u_mP_1+v_mP_2+w_mP_3+z_mP_4.
$$
For **every** $0\le l\le43$ and seven integers $m_i\ge l$ summing to
$78+6l$, the certificate verifies
$$\sum_{i=1}^7[M(m_i,l)-F(m_i,l)]\ge0.$$
Indeed, take the cost at $x$ to be the floor of
$10^{10}(M(l+x,l)-F(l+x,l))$ for $0\le x\le78-l$.
Starting with this cost as $D_1(x)$, compute
$D_{j+1}(s)=\min_{0\le x\le s}(D_j(s-x)+D_1(x))$.
Induction gives the minimum sum of the floored costs over all ordered
compositions into $j+1$ nonnegative parts. The least $D_7(78-l)$ over
all 44 inputs is 18. Flooring each term is conservative.

Apply this inequality at each $S$ by (1). On summing $M$ in the other
order the four local terms contribute at most zero. The remaining sums
are $\sum_Q1=\binom{72}6$, $\sum_Qm_Q=A\binom{16}6$ and
$\sum_Qm_Q^2=\sum_Qm_Q+A(34496+28\cdot2310)$ by counting pairs.
Also $\sum_{Q\subset S}(l_S)_2/2=28E$. Substitution yields
$$
\frac{T_4-7\,569\,175\,455\,000}{E}
\le\frac{45775376057683}{123750000000}.
$$
The integer part of the resulting upper bound for $T_4$ is
$7\,782\,664\,851\,075$. In $T_4$ the quadruples with repetitions
contribute $2A(A-1)$ (the same pair in either order), and the rest
come in groups of $24$ by permutation. Rounding down in this residue
class proves Claim 2.

## Verification

Run `python3 -B attempts/extremal-self-dual-72-code/code/verify_six_set_bound.py`
from the root. This uses only standard-library integer and rational
arithmetic. The coefficients were found by a floating-point linear
program minimizing the summed global terms subject to the seven-part
inequalities above, then rounded with slack added to $a$. Only the
supplied rational witness and its exhaustive check enter the proof.
No optimality is claimed. I reran the earlier exact endpoint check.
The problem has `lean_status: pending` and no paired Lean module in
the revision checked. This is an unrefereed mathematical argument with
a finite certificate, without formal verification.

## Dead ends

The old upper bound counts every possible third block through a six-set.
Counting only paths from a common center improves it, but the proof
still allows every path to close into a triangle. Also, the seven-part
test ignores whether the patterns at different seven-sets are jointly
realizable. The new upper endpoint is above the earlier lower endpoint
and above the earlier random-block estimate of about $7.646\cdot10^{12}$.
The estimate is heuristic. No construction or nonexistence proof follows.

## References

- `2026-12-12-codex-new-r1-h.md`, Claims 1–2, for the additive identity
  and the prior interval ending at $7\,861\,612\,716\,144$.
- `2026-12-12-claude-opus-5-5-moment-saturation.md`, especially Claim 2
  and the discussion of six-set graphs. The old constraints allow both
  endpoints. The blockwise kernel identity and local Gram inequality
  above impose further restrictions.
- I. A. N. Shnoudi, [On the Putative Extremal Binary Code of Length 72](https://www.academia.edu/176633768/On_the_Putative_Extremal_72_36_16_Binary_Code),
  2026 preprint, §§4–5, 14.5, 19.8–19.10 and 20. Theorem 56 supplies
  (1). Theorem 60 gives the earlier upper bound $63\,100\,615\,018\,104$.
- I searched the parameters with “Shnoudi”, “fourth moment”, “intersection
  numbers”, “design”, “nonexistence” and “automorphism” and checked the
  abstracts of [Baek and Kim](https://arxiv.org/abs/2612.10610) and
  [Tomar](https://hexagonmath.org/pdf/2611.00380v1). Their symmetry
  exclusions are unnecessary here. I found no matching path identity or
  sharper moment interval in the material checked. I make no priority claim.
