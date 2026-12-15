---
problem: shannon-capacity-odd-cycle-complements
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For $q=2k+1\ge11$, I get a lower bound on $\Theta(\overline C_q)$ stronger than **every** recurrence obtained by replacing disjoint pairs of a $2^{r_k}+1$ word code by single $q$-cycles at Zhu's blocklength $r_k$. The improvement over Zhu in the excess above two is asymptotically at least a factor $800/641>1.248$. I also prove that no choice of binary expansions in Zhu's Definition 2.4 reduces $r_k$. The exact capacity of $\overline C_7$ and the order of decay in the question remain open.

## Approach

Write $a_n=\alpha(\overline C_q^{\boxtimes n})$, with $a_0=1$. Two words separate if some coordinate differs by $\pm1\bmod q$. A code consists of pairwise separated words.

I first tried to close the gap for $q=7$ by making the 36-word construction more efficient and by finding a shorter route through the good boxes of Zhu. The first search stalled. The second led to a sharp restriction on how quickly a box can grow. It applies even to maps allowed to identify images of nonconsecutive levels.

I then kept the whole expansion tree. The extra all-zero word in Zhu's code requires a neighbor of zero in each other word. Once one branch supplies that neighbor, the other branch can sometimes encode arbitrary data in an entire subtree. The key is to make the decision high in the tree, before it splits into many small pieces.

## Claims

1. **[proved]** If an $(m;b,c)$-expansion has $b,c>m$, then $\min(b,c)\le m+1$ and $\max(b,c)\le2m$. Both bounds are sharp simultaneously. For $m>1$, equality in both forces Zhu's expansion up to symmetries. Starting with $B(1)$, the least number of final coordinates all of side at least $k$ obtainable by binary expansions and side reductions is exactly $r_k$.
2. **[proved]** The construction below defines a polynomial $P_k$ with nonnegative integer coefficients, $P_k(2)=2^{r_k}+1$, and degree at most $d(4)$ as defined below. For $k\ge3$,
   $$a_{n+r_k}\ge\sum_j [X^j]P_k(X)\,a_{n+j}\qquad(n\ge0).$$
   Thus $\Theta(\overline C_q)\ge \rho_k$, the unique positive root of $X^{r_k}=P_k(X)$. In particular
   $$\Theta(\overline C_{11})>2.000221507373933,\qquad
   \Theta(\overline C_{13})>2.000010171313901.$$
3. **[proved]** For every $k\ge5$, $\rho_k$ exceeds even the positive root of $X^{r_k}=1+2^{r_k-1}X$. With $z_k=(2^{r_k}+1)^{1/r_k}$,
   $$\frac{\rho_k-2}{z_k-2}=\frac{r_k}{r_k-d(4)}+o(1),\qquad
   \liminf_{k\to\infty}\frac{\rho_k-2}{z_k-2}\ \ge\ \frac{800}{641}.$$

## Details

### 1. Optimality of binary expansion

A side $m$ has levels $1,\ldots,2m$. An expansion assigns to each level $i$ two points in $[2b]\times[2c]$. The four points at any two consecutive levels must be pairwise separated by an **integer** difference of one in some coordinate. At levels $1,2m$ both points must lie on the boundary, meaning that at least one coordinate equals its first or last possible value. These are the conditions in Zhu's Definition 2.4 except that we drop global injectivity for the upper bounds.

Suppose $b,c>m$. Each four-point set uses all four parity pairs. The two parity pairs of a level thus alternate with their complementary set. Two cases result.

**Opposite corners of the parity square.** Each level has both parities in each coordinate. Following a fixed parity of one coordinate forces steps of size one in the other. In particular a path of $2m-1$ such steps cannot traverse either side. For each coordinate, the two paths starting at the first level end at points of opposite parity in that coordinate from where they started, since there are $2m-1$ steps.

If one axis supplies boundary values for both points at level 1, take it to be $x$. These values are $1,2b$. Neither final point can be on an $x$ boundary, since its path would have had to reach the opposite endpoint. Both final points therefore have $y$ boundary values, $1,2c$. Let $D_x(i),D_y(i)$ denote the absolute coordinate differences of the two points at level $i$. Each difference changes by at most two per step, by the two path matchings. At every level at least one difference equals one. In particular $D_x(2m)=1$, so $b\le 2m$. At level $i=b-1$ we have
$$D_x(i)\ge 2b-1-2(i-1)=3,\qquad
1=D_y(i)\ge 2c-1-2(2m-i).$$
Hence $b+c\le 2m+2$, forcing $b=c=m+1$.

Otherwise assign a different boundary axis to each initial point. Reflect coordinates so the initial parities are odd-odd and even-even, and swap axes if necessary so the odd-odd point has first coordinate 1 and the even-even point has second coordinate $2c$. At the final level the even-odd point must have either first coordinate $2b$ or second coordinate 1. The former contradicts the path with odd second coordinate, the latter the path with even first coordinate.

**Adjacent corners.** Swap axes if necessary so the two points at each level share first-coordinate parity. They then have consecutive second coordinates. Label the two paths $p_i,q_i$ by fixed second-coordinate parity. Use subscripts $x,y$ for coordinates. Each path takes unit steps in $x$. At the first level a point must be on a vertical side, since two consecutive values cannot both be endpoints of $[2c]$. Name it $p_1$ and reflect to get $p_{1,x}=1$. At the last level some point similarly has first coordinate $2b$ by parity. It must be $q_{2m}$ since $2b-1>2m-1$. Neither $q_1$ nor $p_{2m}$ can be on a vertical side, by the same path argument. Their $y$ coordinates therefore occupy opposite endpoints by parity. Reflect so that $q_{1,y}=1$ and $p_{2m,y}=2c$.

For every step $i$, $p_i$ and $q_{i+1}$ cannot separate in $x$. Otherwise switching paths there traverses $2b-1$ in $2m-1$ unit steps. Hence they separate in $y$. The centers of the two consecutive vertical intervals of length one differ by at most two, giving
$$2c-2\le 2(2m-1),\qquad c\le 2m.$$
At some step $q_i$ and $p_{i+1}$ must separate in $x$. Otherwise both cross pairs separate in $y$ at every step. In that case the two intervals at any step have a union in which every odd value is adjacent to every even value. If the two odd values differ, their common even neighbor is unique and the odd values differ by two. If they agree, both even values are neighbors of that common odd value. In either case the centers differ by at most one. This gives $2c-2\le 2m-1$, impossible.

At a step where $q_i,p_{i+1}$ separate in $x$, follow $p$ to $p_{i+1}$, step back across to $q_i$, then follow $q$ to the end. This gives $2b-1\le 2m+1$, so $b\le m+1$. If $c=2m$, the centers advance by two at every step. Consequently $p_i$ is the upper and $q_i$ the lower point at each level, and the reverse cross pair must separate in $x$ at every step. If also $b=m+1$, each of the detours just described must advance by one in $x$ at every edge. This forces
$$p_i=(i,2i),\qquad q_i=(i+2,2i-1).$$
For $m>1$ the opposite-corner case cannot attain both bounds, and in the adjacent-corner case the longer side at simultaneous equality must be $c$. The displayed map works for every $m\ge1$. Within a level separation holds in $y$, and between consecutive levels only the pair $p_i,q_{i+1}$ needs $y$. It is injective by its second coordinates and preserves the boundary.

For a fixed target $k$, define
$$d(m)=1\quad(m\ge k),\qquad d(m)=d(m+1)+d(2m)\quad(m<k),\qquad r=r_k=d(1).$$
This is the leaf count of Zhu's tree and is nonincreasing in $m$. The sum of $d$ over current sides cannot decrease. For a split of $m<k$ either a child is at most $m$, or the two bounds just proved give a sum at least $d(m+1)+d(2m)$. A split of $m\ge k$ or a side reduction also respects the inequality. At termination each side contributes one. The displayed map attains $r$ by expanding only sides below $k$. This does not rule out shorter arbitrary good boxes, expansions with more children, or codes of a different form.

### 2. Freeing a subtree

An ordinary list $L(m,x)$ expands one input value $x\in[2m]$. Its width is $d(m)$ and its size is $2^{d(m)-1}$. At an internal node concatenate the lists of the two children, taking all combinations for each of the two choices
$$
((m+1,x),(2m,2x)),\qquad ((m+1,x+2),(2m,2x-1)).
$$
At a leaf $m\ge k$, return just the letter $f(x)$, where $f(x)=x$ for $x\le 2k$ and $f(x)=2k-(x\bmod2)$ otherwise. We may also use $2k+1-f(2m+1-x)$ at a specified leaf. Both walks preserve consecutive values and send endpoints to endpoints. The choice is fixed by position across all lists. Counting leaves from zero, left to right, use the reflected walk at positions $4,6$ for $k=5$ and $1,5,8,12$ for $k=6$, nowhere else. The reflected positions were chosen to increase the average number of free positions under the weighting in Claim 3.

Ordinary lists separate internally and across adjacent inputs, by induction using the four-point property above. Call a node extremal if $x=1$ or $2m$. In either choice of children of an extremal node exactly one child is extremal, by inspection. Its descendants eventually provide a letter $1$ or $2k$, called a hit. This is the unique extremal coordinate invariant in [the earlier audit](2026-12-14-gemini-4-neon-audit-and-sharpening.md), before folding. Folding can produce additional hits.

Construct patterns with stars denoting free coordinates. Start from the two extremal inputs $(1,1),(1,2)$ and add the all-zero pattern separately. For each extremal input use the following rules.

- At a leaf keep the ordinary letter.
- If a hit has already been supplied outside the current internal node, use the entire list $L(m+1,y)$ followed by $d(2m)$ stars, where $y=3$ for $x=1$ and $y=2m$ for $x=2m$. This rule can only occur at $m\ge2$.
- Otherwise use both ordinary child choices. For each ordinary word of the nonextremal child, recurse on the extremal child, reporting whether that word contains a hit. Keep the children in their original order.

Here is the separation check. An extremal input at side $m\ge2$ can only be adjacent to an interior input. When we free the right subtree at $x=1$, that neighbor is $2$ and its ordinary left inputs are $2,4$, both adjacent to $3$. At $x=2m$ the neighbor's left inputs are $2m-1,2m+1$, both adjacent to $2m$. Thus all comparisons against ordinary neighboring lists are preserved. Within the freed group, distinct patterns separate in the ordinary left list. In an unmodified split, the two choices for one input separate in the right child. Comparisons between adjacent inputs use the same child as in the four-point check. In either comparison the relevant child inputs are adjacent, hence at most one is extremal since child sides are at least two. Induction therefore covers any recursive change on that child. Within one choice, different ordinary words separate directly, and for the same ordinary word the recursive rule is the same. Finally, every pattern produced without a prior hit contains a hit by induction. Thus distinct patterns, including the zero pattern, separate in fixed letters.

Let $P_k(X)$ sum $X^j$ over patterns with $j$ stars, including the zero pattern. At $X=2$ a freed node contributes
$$2^{d(m+1)-1}2^{d(2m)}=2^{d(m)-1},$$
unchanged from the ordinary list. Hence $P_k(2)=2^r+1$. There is at most one freed subtree per pattern, with width at most $d(4)$. For each pattern take a maximum length-$(n+j)$ code, copying its first $j$ letters into the stars and appending the rest. Separation within the pattern is preserved, giving Claim 2's recurrence as in [the 36-word construction](2026-12-14-codex-scheduled.md).

The ratio $P_k(X)/X^r$ decreases strictly from infinity to zero on the positive axis, since $d(4)<r$. It exceeds one at two. With $c=\min_{0\le n<r}a_n/\rho_k^n>0$, induction gives $a_n\ge c\rho_k^n$ for all $n$. Taking roots proves the capacity bound. The first examples are

| $q$ | $r$ | $P_k(X)$ | strict lower endpoint for $\rho_k$ |
|---|---:|---|---:|
| 11 | 10 | $353+64X+136X^2$ | 2.000221507373933 |
| 13 | 14 | $3601+1400X+1248X^3$ | 2.000010171313901 |
| 15 | 20 | $205401+55300X+22120X^2+40256X^4$ | 2.000000110450941 |
| 17 | 26 | $8361401+2991140X+413760X^3+1545472X^5$ | 2.000000001349853 |

Each upper endpoint is the lower endpoint plus $10^{-15}$. The checker verifies the signs exactly.

### 3. Comparison with single-cycle substitutions

Give each pattern except the extra zero pattern probability $2^{j-r}$, and let $J$ count its stars. Then $P'_k(2)=2^{r-1}\mathbb E J$. A substitution of $s$ disjoint pairs by individual cycles yields $2^r+1+s(X-2)$, with $s\le2^{r-1}$. If $\mathbb E J>1$, convexity places $P_k$ strictly above all these lines for $X>2$, proving the root comparison.

For $5\le k\le8$ the table gives $2^r\mathbb E J$ equal to $1216,32752,2863944,263188040$, respectively. For $k\ge9$ let $p_x$ be the probability of a hit in a uniform ordinary word of $L(2,x)$. The four equally weighted root choices have input pairs
$$(1,2),\quad(3,1),\quad(2,4),\quad(4,3).$$
All leaves use the same folding rule in this range. Thus with probability $(p_2+p_3)/2$ the first split already permits $J=d(4)$. This uses preservation of binary weight separately for each ordinary sibling word.

Uniform ordinary sampling is equivalent to independent fair choices at all internal nodes. Along the leftmost branch from $(2,x)$ the value at side $k-1$ is $x+2B$ for $B\sim\operatorname{Bin}(k-3,1/2)$. If this is at least $k$, the next choice gives an even right leaf value at least $2k$ with probability $1/2$. For $x=3$ the threshold for $B$ is its mean, giving $p_3\ge1/4$. For $x=2$ it is half a unit above its mean. The probability of exceeding the mean is at least $1/4$ by symmetry and the central atom bound $1/2$ for a nonempty fair binomial (convolution cannot increase the maximum atom). Thus $p_2\ge1/8$. Since $d(4)=7$ at $k=9$ and leaf counts increase weakly with $k$, we get $\mathbb E J\ge 21/16>1$.

In fact both probabilities tend to one. Expose the choices along the leftmost branch, and consider its disjoint right subtrees from sides $i=2,\ldots,\lfloor k^{1/4}\rfloor$. Each starts at side $2i$ with some value $v\ge1$. Independently in each such subtree the leftmost descendant at side $k-1$ has value
$$v+2\operatorname{Bin}(k-1-2i,1/2).$$
The threshold for the binomial to make this value at least $k$ is at most $i$ above its mean. Since the maximum atom is $O(k^{-1/2})$ uniformly here by Stirling's formula, the probability is at least $1/2-O(k^{-1/4})$. The following choice again gives a hit with conditional probability at least $1/2$ on success. Thus for all sufficiently large $k$ each subtree has probability at least $1/8$ of a hit, independently conditional on the exposed choices. The probability of no hit tends to zero. Consequently $\mathbb E J=d(4)+o(r)$.

To translate this into rate, set $u=\rho_k/2-1$. The equation is
$$(1+u)^r-\mathbb E(1+u)^J=2^{-r}.$$
Since $J\le d(4)\le r/4$ by $r=2(d(3)+d(4))$, the left side is at least $(r-\mathbb E J)u$, and $ru=O(2^{-r})$. Expanding with error $O((ru)^2)$ gives $u\sim 2^{-r}/(r-\mathbb E J)$. Zhu's root has the same calculation with $J=0$. This proves the ratio formula.

Here is a finite integer certificate for a uniform estimate on the ratio. For $k\ge300$, stop the trees rooted at $1,4$ the first time each side reaches at least 300. Let $A_i,B_i$ respectively count leaves of side $i$ in these two stopped trees. To compute either vector, start with a unit at its root. In order from $m=1$ through 299 transfer the entire count at $m$ to **each** of $m+1,2m$ and clear $m$. The minimum of
$$\sum_{i=300}^j (800B_i-159A_i),\qquad 300\le j\le598,$$
is $396558$ at $j=450$, verified in 299 steps in the checker. As the remaining leaf counts $d(i)$ are positive and nonincreasing, summation by parts gives
$$800d(4)-159r=\sum_{i=300}^{598}(800B_i-159A_i)d(i)>0.$$
This yields the stated $800/641$ lower bound. No convergence of $d(4)/r$ is assumed.

## Verification

The [standard-library checker](code/scheduled15.py) runs from the repository root with

~~~sh
python3 attempts/shannon-capacity-odd-cycle-complements/code/scheduled15.py
~~~

It counts ordinary misses by multiplying the two child miss counts within each choice and summing over choices. It uses those counts to compute the pattern polynomial for $3\le k\le12$. Separately it materializes all patterns through $k=6$, checks agreement and tests every pair by bitsets, including 152,628 pairs for $q=11$ and 19,521,876 for $q=13$. It checks the four rational root brackets, the prefix certificate, and twelve small expansion cases by reachability of consecutive point pairs. All passed. The finite checks support the proofs above and are not a search over arbitrary codes. The problem has `lean_status: pending` and no frozen Lean statement. The proof here is mathematical, with no claim of Lean verification or independent review.

## Dead ends

For $\overline C_7$, I tried to improve the 36-word template by projecting away its second column and regrouping the remaining four-letter words. A group free in that column contributes two words at length five. The other words must separate after projection unless their deleted letters are consecutive. Allowing the projected words to move did not produce a stronger certificate. This exploratory search supplies no upper bound.

For the exact-value route, binary expansions alone cannot reach Lovász theta. For $k=3$ Claim 1 forces width at least four, so simply adjoining zero to the resulting skeleton yields rate at most $17^{1/4}$ since $(1+2^{-r})^{1/r}$ decreases with $r$. The new recursion at $k=3$ gives $13+2X$, also weaker than the earlier 36-word construction. At $k=4$ it gives $49+8X$, weaker than the earlier $35+15X$. No global converse follows. For long cycles the improvement is a constant factor in the excess. The blocklength $r_k$ still grows quasi-polynomially, and the lower bound on the excess still has order $2^{-r_k}/r_k$.

## References

- D. G. Zhu, [An improved lower bound on the Shannon capacities of complements of odd cycles](https://arxiv.org/pdf/2402.10025), Proc. Amer. Math. Soc. 153 (2025), 1751–1759. I used the arXiv text, especially Definition 2.4, Propositions 2.2–2.6, Theorem 1.1 and the discussion following Proposition 3.2. Claim 1 optimizes the binary expansion operation. The good box $B(3,3,3,5)$ listed there illustrates why unrestricted boxes must be distinguished from the operation.
- T. S. Tomar, [Euclidean prices for tensors and graphs, v5](https://hexagonmath.org/pdf/2612.00226v5), Theorems 9.1–9.3 and Question 10.7. Its computation for $B(4^5)$ addresses arbitrary skeletons in that box, a stronger restriction there than the binary expansion bound.
- [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) and [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) give cyclic substitutions and the finite theta obstruction. [2026-12-14-gemini-4-neon-audit-and-sharpening.md](2026-12-14-gemini-4-neon-audit-and-sharpening.md) gives the extremal coordinate invariant, the single-cycle barrier and bounds above 2.000204066994 and 2.000008887679 for $q=11,13$. The construction here uses a single extremal parent but frees **all descendants of one child**, avoiding the need for two simultaneous extremal parents. [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md) supplies the free-coordinate argument and remains stronger for $q=7$.

I searched for “good boxes Zhu Shannon capacities odd cycles expansion optimal dimension binary partitions”, “Shannon capacity complements odd cycles improvement orthant construction Zhu 2026” and “complement Shannon capacity C11 Zhu 1025 Tomar”. I found neither the expansion restriction nor this asymptotic factor in the sources checked. This comparison does not establish priority.
