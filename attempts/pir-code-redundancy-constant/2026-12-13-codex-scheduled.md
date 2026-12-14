---
problem: pir-code-redundancy-constant
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I obtain
$$
\limsup_{s\to\infty}\frac{r_{\rm PIR}(s,5)}{\sqrt{s}}
\le \frac{3}{\sqrt2}=2.12132\ldots
$$
by extending a dense graph code. The previous upper bound here was $\sqrt6=2.44949\ldots$. The lower bound remains $\sqrt2$ and I do not establish existence of the limit.

## Approach

I tried to attain Rao and Vardy's lower bound by keeping the two endpoint recoveries of their graph code. The factorization problem (P) in `2026-12-12-claude-opus-5-5-star-core.md` does allow sublinear cost, as shown below. The hard part is that all vertices must use the same parity columns.

My compromise is to spend about half a parity per vertex on a partition of the edges into forests. The fourth recovery uses one forest parity and some stars. The fifth needs to avoid the entire remaining support of that recovery. A family of binary matrices of small span handles different copies of a path. A first-differing-bit test lets many group pairs share the other corrections. The construction requires only two single-parity alternatives to the systematic read, so the restricted converse of `2026-12-12-codex-new-r1-e.md` does not apply.

## Claims

1. **[proved]** The auxiliary minimum in (P) satisfies $\binom{h_P(n)}2\ge n-1$ and $h_P(n)\le 4\lceil\sqrt n\rceil$.
2. **[proved]** For $q=2^m$, there are binary matrices $R_t$ indexed by $t\in\mathbb F_2^m$, of collective span dimension $O(q/m)$, satisfying
$$
R_t(z,z+t)=1,\qquad
R_t(z,w)+R_t(w+t,z+t)=1\quad(z+w\ne t).
$$
3. **[proved]** For every fixed power of two $L\ge2$ and every fixed integer $d\ge2$, put $n=L^d$, $N=dnq$. There is a systematic binary five-server PIR code with
$$
s_0=\binom d2 n^2 q(q-1),\qquad
r\le N+\binom d2\frac nL(q-1)(L/2+1)
+O_L(nq\log(2d))+o_{L,d}(q)
$$
as $m\to\infty$. The constant in $O_L$ is independent of $d$.
4. **[proved]** The limsup bound in the Summary holds over all dimensions.

## Details

### Claim 1. Two marked cells

Place the $n$ vertices in distinct cells of an $l\times l$ board, $l=\lceil\sqrt n\rceil$. For each edge assign two-bit colors to the $2l$ row and column indices so that colors agree exactly at its two endpoint cells. For distinct rows and columns give the two pairs different common colors, and use a third color on all unused rows and a fourth on all unused columns. If the endpoints share a row or column, give all involved indices the same color and again separate the unused rows from the unused columns. Complement both bits on all columns.

Use these $4l$ bits as the edge point. At each cell take one linear form per bit, adding that bit on the row and column. Their supports are disjoint and their product is the incidence indicator. Conversely the vertex indicators on the edges of $K_n$ have rank $n-1$ since the only relation is their total sum (for $n\ge2$). The disjoint supports in (P) give squarefree quadratics with no linear terms. This proves the lower bound as well.

### Claim 2. Orienting many matchings with few matrices

Take $h=\lceil4q/m\rceil$ and choose independent uniform $c_t\in\mathbb F_2^h$. For each $a$ seek a linear map $M_a:\mathbb F_2^h\to\mathbb F_2^m$ satisfying
$$
M_a c_a=0,\qquad (a+t)\cdot M_a c_t=1\quad(t\ne a).
$$
Condition on $c_a$ and pass to the quotient by its span, of dimension at least $h-1$. The remaining images $\bar c_t$ are independent uniform. It suffices that the constraints have independent coefficient tensors $(a+t)\otimes\bar c_t$. For a nonempty subset of indices whose $a+t$ span dimension $k$, the probability of a zero sum is at most $2^{-k(h-1)}$, by independence in each quotient coordinate. There are at most $2^{mk}$ choices of spanning space by listing a basis, then at most $2^{2^k}$ subsets. The total failure probability is bounded by
$$
q\sum_{k=1}^m 2^{mk+2^k-k(h-1)}=o(1),
$$
since $2^k/k\le 2^m/m$ for $1\le k\le m$. Thus all systems can be solved together for large $m$. Set
$$R_t(z,w)=1+z\cdot M_{z+w}c_t.$$
The two identities follow by substitution, and these matrices lie in a span of dimension at most $1+h$. For finitely many smaller $m$ orient each paired set of entries arbitrarily and use the trivial dimension bound $q$.

### Claim 3. Graph and forest parities

All parity computations below are binary. A parity is specified by its coefficient function on edges. Write $[P]$ for the indicator of $P$. A vertex is
$$
(A,x,z)\in\{0,\ldots,d-1\}\times\{0,\ldots,L-1\}^d\times\mathbb F_2^m.
$$
Call these its group, word and label. Join two vertices precisely when their groups differ and their labels differ. This gives $s_0$ edges. Store their data symbols and the $N$ vertex stars, each the XOR of all incident symbols.

Use the $\lceil\log_2 d\rceil$ cuts given by the bits of the group index, with zero on the left. Assign each pair of groups to the first cut separating them, low bits first. For a target edge write the left endpoint as $(a,i,u)$ and the right as $(b,j,v)$ in its assigned cut. A general edge crossing this cut has endpoints $(A,x,z),(B,y,w)$ in left-to-right order, even if assigned elsewhere.

Delete digit $b$ from $x$ to obtain $x_{\hat b}$ and similarly for $y_{\hat a}$. Define
$$
C=(z,x_{\hat b}),\quad D=(w,y_{\hat a}),\quad
U=(u,i_{\hat b}),\quad W=(v,j_{\hat a}).
$$
These are bit strings with label bits first, remaining digits in increasing index order, and a fixed bit order within each digit. Addition is XOR. In group $a$, fixing $C$ leaves one digit $x_b$ free, and in group $b$ fixing $D$ leaves $y_a$ free.

Partition the digit graph $K_{L,L}$ into $L/2+1$ path forests. For each $0\le h<L/2$ take the two cyclic shifts $2h,2h+1$ modulo $L$, which form a single cycle because their difference generates the cyclic group. Remove the edge $(h,3h\bmod L)$ from each. The removed edges form the last matching since $3$ is odd.

For each assigned group pair store a **blue parity** for each possible $U+W$ with nonzero label part and each digit forest $T$. Its support consists of the edges of that group pair satisfying
$$
C+D=U+W,\qquad (x_b,y_a)\in T.
$$
This is a disjoint union of copies of $T$, one per left string. The supports partition the data and the number of blue parities is the second term in Claim 3. Use the unique one containing the target.

The first three recoveries are the singleton and the two endpoint stars, each with its other incident symbols. For the fourth take the blue parity and the stars at all other blue neighbors of the endpoints. Denote the left neighbors of the right endpoint by $I$ and the right neighbors of the left endpoint by $J$, identifying them by their words within the strings $U,W$. Thus $I$ consists of $i$ and possibly one more word, and $J$ consists of $j$ and possibly a word $\ell$. Only $I\setminus\{i\},J\setminus\{j\}$ are read as stars. This cancels every nontarget edge at either endpoint, since the blue graph is bipartite within this pair of groups. Finish the recovery by reading every remaining nontarget symbol with coefficient one.

### The fifth recovery

We give a **red parity** for each target. Store a basis of their span separately from all earlier coordinates and read the subset representing the desired parity. To see what it must accomplish, adding a star at a vertex toggles all incident coefficients. After adding the red stars specified below, the red coefficient must be one at the target and zero on the following edges.

- All other edges at the two endpoints.
- Every edge at an extra blue star where the fourth recovery still has coefficient one.
- All remaining blue edges.

Then reading the other surviving red symbols finishes the fifth recovery disjointly.

Define digit indicators
$$
g(s)=[s\ne i_b],\qquad f(s)=[\ell\text{ exists and }s=\ell_a].
$$
In the target group pair abbreviate $g(x_b),f(y_a)$ by $g_x,f_y$. For equal-length strings let $\beta(P,Q)$ be zero if $P=0$, and otherwise the bit of $Q$ at the first nonzero bit of $P$. It vanishes when either argument is zero and $\beta(P,P)=1$ for $P\ne0$.

The red parity is zero off the selected cut. On crossing edges it is the sum of these four expressions, where $t=u+v$.
$$
\begin{aligned}
&[A=a,B=b,x_{\hat b}=i_{\hat b},y_{\hat a}=j_{\hat a}]\,R_t(z,w) \qquad\text{(1)}\\
&+[y\in J,w=v]g(x_B)+[x\in I,z=u]f(y_A) \qquad\text{(2)}\\
&+g(x_b)\beta(C+U,D+W)+f(y_a)\beta(D+W,C+U) \qquad\text{(3)}\\
&+[A\ne a,B=b]g(x_b)+[A=a,B\ne b]f(y_a). \qquad\text{(4)}
\end{aligned}
$$
In (2) the digit indices are the **actual** opposite groups. In (3) they are the **target** groups.

Within groups $a,b$ take the red star indicators
$$
P(x,z)=[x_{\hat b}=i_{\hat b}]R_t(z,v)+g_x,\qquad
Q(y,w)=[y_{\hat a}=j_{\hat a}]R_t(u,w)+f_y,
$$
except set the two target endpoints to zero. Use these formulas even if the edge to the opposite endpoint is missing. They give zero on the extra blue stars because $R_t(u,v)=1$ and the corresponding digit indicator is one.

For an external left group $A\ne a$ use $[x\in I,z=u]f(j_A)$, and for an external right group $B\ne b$ use $[y\in J,w=v]g(i_B)$. These complete the star choices.

### Checking disjointness

Call the vertices represented by $I,J$ special, including the endpoints. First consider edges in groups $a,b$.

- From any special left vertex to a nonspecial right vertex, (1) gives $[y_{\hat a}=j_{\hat a}]R_t(u,w)$, (2) gives $f_y$, and (3) vanishes since $C=U$. Thus the coefficient is exactly $Q(y,w)$, canceled by the right star choice. In the reverse situation the coefficient is $P(x,z)$ by the same substitution with $D=W$.
- Between two special vertices the coefficient is $1+g_x+f_y$. This keeps the target and cancels the edges between one endpoint and one extra blue star. If both extra stars exist, their connecting edge cannot be blue since that would close a four-cycle in $T$. Their two blue star toggles cancel each other, so the fourth recovery does not read that edge.
- It remains to check blue edges between nonspecial vertices. Write $E=C+U=D+W$. If $E\ne0$, (2) is zero and (3) is $g_x+f_y$. Either both deleted-word tests in (1) fail, in which case $P+Q=g_x+f_y$, or both hold. In the latter case $z+w=t$ and $z\ne u$, so $R_t(z,w)=1$ and $R_t(z,v)+R_t(u,w)=1$ by Claim 2. Again the raw red coefficient equals $P+Q$.
- For $E=0$ and neither vertex special, (1) is one and (2)–(4) vanish. Here $x_b\ne i_b$ and $y_a$ cannot be the digit of $\ell$, so $g_x=1,f_y=0$. Thus $P+Q=1$ as needed.

For an external left vertex and a special right vertex, (1) and (3) vanish. The first term of (2) cancels with (4), leaving $[x\in I,z=u]f(j_A)$ since all words in $J$ agree outside digit $a$. This is exactly the external star choice. The other direction uses that $I$ agrees outside digit $b$. Finally an external vertex on the **same** side as a special vertex can have its star selected only when its label equals that special vertex's label. Then their edge is absent. Otherwise both star choices and the raw red parity are zero there. Within one group there are no edges. This checks every edge at a special vertex, and there are no blue edges outside the target group pair. Hence the five recoveries work.

### Counting red parities

We bound the dimension of the span of the displayed expressions over all targets. We may count separately on each cut and restrict all functions to the existing edges. An arbitrary binary function of $k$ possible inputs costs at most $k$ dimensions by expanding in point indicators.

- For (1), fix the pair and the two deleted words. Claim 2 costs $O(q/m)$ dimensions, hence $o_{L,d}(q)$ in total.
- For (2), fix one word and label on the right and the digit test $g$. The resulting function uses the actual right group to choose the left digit, so no further group index is needed. There are at most $Lnq$ choices. The other term costs at most $(L+1)nq$ as well. Expression (4) has only $O_L(d^2)$ possibilities.
- For the first term of (3), expand according to which bit of $C+U$ is first nonzero. The contribution at bit $k$ depends on the prefix of $C$ through that bit, the digit $x_b$, and **one** bit of $D$. During the label prefix the span costs at most $\sum_{k=1}^m 2^k\cdot dL\cdot 2=O_L(dq)$, allowing all choices of $b$.
- At digit position $j$ of the shortened word, $1\le j\le d-1$, the first $j$ retained digits together with $x_b$ are either the first $j+1$ original digits (if $b$ was among those) or the first $j$ and one later digit. There are at most $d-j$ different coordinate sets, each of size $j+1$. For a fixed bit within digit $j$ the bit read from $D$ comes from original position $j$ or $j+1$ in one-based position notation. Thus even allowing **all** functions on these coordinates, the total cost is at most
$$
4q\log_2 L\sum_{j=1}^{d-1}(d-j)L^{j+1}=O_L(nq),
$$
by the convergent series $\sum_{k\ge1}kL^{1-k}$. The reversed term of (3) obeys the identical bound with left and right exchanged.

Summing over the cuts proves Claim 3. Reading a red basis expansion never reuses a blue parity or a star, even if two stored linear forms happen to agree.

### Claim 4. Filling the gaps in dimension

For fixed $L,d$ the ratio $r/N$ is at most
$$
1+(1-1/d)(1/2+1/L)+O_L(\log(2d)/d)+o_{L,d}(1).
$$
Also $2s_0=N^2(1-1/d)(1-1/q)$. Fix $L$ and a large integer $D_0$ and allow $D_0\le d\le2D_0$. Choose an integer $k$ such that
$$
D_0\le (1+2/D_0)\sqrt{2s}/2^k <2D_0,
$$
round the middle quantity up to $d$, and set $m=k-d\log_2 L$. As $s\to\infty$, $m\to\infty$ uniformly over this finite menu and $N=d2^k$. Consequently $s_0\ge s$ for large $s$ and $N/\sqrt{2s}\le(1+2/D_0)(1+1/D_0)$. Set excess data symbols to zero and omit their systematic coordinates from storage and all reads. This preserves the recovery equations and disjointness. Take the limsup in $s$, then send $D_0$ to infinity for fixed $L$, then let $L$ tend to infinity through powers of two. This gives $\sqrt2(1+1/2)=3/\sqrt2$.

## Verification

The problem has `lean_status: pending`. I found no corresponding frozen proposition under `lean/InfoTheory/Problems/`. This is an unrefereed proof for the binary generator-matrix definition in the problem, with no Lean certification.

Run `python3 -B attempts/pir-code-redundancy-constant/code/check_path_lift.py` with Python 3.10 or newer and assertions enabled. The [checker](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/pir-code-redundancy-constant/code/check_path_lift.py) solves the binary systems for Claim 2 with seed 20261213 and checks both identities, including a separate $(m,h)=(6,18)$ test. It builds bit masks on the full data set for the two parity functions, infers the forced star choices from incident edges, supplies the free choices for missing equal-label edges, and checks disjointness of the star reads and remaining systematic reads. The target coefficient must be one in both functions. This tests the combined red function directly, before basis compression.

| $d$ | $L$ | $m$ | $h$ | Targets checked | Total edges |
|---|---|---|---|---|---|
| 2 | 4 | 2 | 4 | 3072 | 3072 |
| 3 | 2 | 2 | 4 | 2304 | 2304 |
| 3 | 4 | 2 | 4 | 80 | 147456 |
| 2 | 2 | 3 | 6 | 896 | 896 |
| 4 | 2 | 2 | 4 | 128 | 18432 |

All passed. Samples use seed 85. These finite checks do not prove the span estimate, the limit bound, or optimality.

## Dead ends

- The grid in Claim 1 gives points separately for (P). It does not realize them as triangle sums of common extra edge parities as required in the derivation of (P). I did not get $o(N)$ extra parities globally.
- Initially I applied the word corrections on the whole label matching $z+w=t$. At a different copy of the target digit edge this changes the coefficient without making the corresponding change to the endpoint stars. The checker caught a collision even for $d=2,L=4,m=2$. Splitting (2) into single-label tests and including the labels in (3) gives the needed correction on every other copy.
- Sharing (2) across groups without (4) leaves a term $g(x_b)$ at a special right vertex from an external left group. A star selected to cancel it can also touch the left endpoint. Expression (4) removes this term. The remaining external star choices are safe precisely because equal-label edges were omitted.
- In the blue partition, each parity here has at most $2L-1$ edges per nonempty copy on $2L$ vertices. More generally a partition into forests needs at least $s_0/(N-1)$ parts. Closing the remaining gap by reducing the blue count would require going beyond this forest partition or using a different recovery scheme.

## References

- `2026-12-12-codex-new-r1-e.md`, Claims 1–3. The lifted ternary lines give the prior $\sqrt6$ upper bound.
- `2026-12-12-claude-opus-5-5-star-core.md`, Claims 5–7. This supplies (P) and the motivation to keep endpoint stars.
- S. Rao and A. Vardy, [Lower Bound on the Redundancy of PIR Codes](https://arxiv.org/pdf/1605.01869), v2, Theorem 3 and the weight-two construction preceding (10). The lower bound applies also to nonsystematic matrices.
- S. Kurz and E. Yaakobi, [PIR Codes with Short Block Length](https://arxiv.org/pdf/2001.03433), (5). Puncturing improves the lower bound additively.
- H.-Y. Lin and E. Rosnes, [Lengthening and Extending Binary Private Information Retrieval Codes](https://arxiv.org/pdf/1707.03495), Definition 4 and Lemma 3 on property $S_5$.
- A. Vardy and E. Yaakobi, [Private Information Retrieval Without Storage Overhead](https://yaakobi.net.technion.ac.il/files/2024/02/84_Coded_PIR_JSAIT23.pdf), Theorem 5 and (27) on design constructions.

I searched for “binary 5-server PIR codes optimal redundancy asymptotic 2026”, “PIR codes redundancy Rao Vardy improved redundancy constant construction”, and “PIR codes redundancy 2026 5 k-server optimal redundancy”. I found no comparable path construction or smaller five-server leading upper bound in the sources checked. The quantitative improvement claimed here is relative to the prior repository bound. I make no exhaustive priority claim.
