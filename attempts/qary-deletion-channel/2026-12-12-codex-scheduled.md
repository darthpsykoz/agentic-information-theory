---
problem: qary-deletion-channel
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

The high-deletion limit is computable for each finite alphabet, including
$q=4$, by finite deletion channels with an explicit stopping rule. This meets
the computable-characterization criterion in the question. For large $q$ a
single repetition length gives the answer up to $O((\ln q) q^{-1/40})$ nats per survivor. In bits
the loss per survivor is $\log_2\ln q+2\log_2 e-1+o(1)$.

## Approach

The computability argument adapts earlier binary comparisons. The main
additional result is a converse for arbitrary inputs as the alphabet grows.
In a Poisson sample, the counts of each letter cost entropy even when the
receiver ignores order. A letter scattered across many runs can also convey
information through their lengths. To bound that gain, randomly designate
some letters as landmarks and measure the uncertainty in the positions of
the others relative to them.

There were no earlier attempts under this problem ID. The entry has
`lean_status: pending` and no paired Lean statement at the revision checked.
The [binary statement](../../lean/InfoTheory/Problems/DeletionChannelHighDLimit.lean)
concerns a different inequality. This is a paper-and-pencil claim only.

## Claims

Use nats throughout the proof. Put $B=\ln q$, $h(v)=-v\ln v-(1-v)\ln(1-v)$ with continuous
endpoint values, and $C(p)=(\ln 2)C_q(1-p)$ for **retention** probability
$p$. Let $J_n(p)$ be maximum mutual information for $n$ input letters.
Write $u(x)=1-e^{-x}$, $r(x)=1-u(x)/x$ for $x>0$.

1. **[proved]** For every integer $q\ge2$, the limit $\ell=(\ln 2)L(q)=\lim_{p\downarrow0} C(p)/p$ exists. For $0<p<1$, $\lambda=-\ln(1-p)$ and $n\ge1$,
   $$
   \frac{J_n(p)-H(\operatorname{Bin}(n,p))}{n\lambda}-h(r(\lambda))
   \le \ell\le \frac{J_n(p)}{np}.
   \tag{1}
   $$
   Taking $p=1/m$, $n=m^2$ gives computable intervals of width $O((B+\ln m)/m)$ for $m\ge2$.

2. **[proved]** Define the loss function
   $$
   f(x)=B r(x)+h(u(x))/x.
   $$
   For $B\ge1024$, let $s$ be the unique root in $[2/B,3/B]$ of
   $$
   (B+\ln(e^s-1))s r'(s)=1.
   \tag{2}
   $$
   With $t=q^{1/40}$,
   $$
   -h(1/q)\le \ell-(B-f(s))\le
   \frac{\ln(e(t+1))}{t}+\frac{t+1}{t^2}.
   \tag{3}
   $$
   In particular,
   $$
   B-\ell=\ln B+2-\ln 2+
   \frac{-\ln B+\ln 2-5/3}{B}
   +O\left(\frac{(\ln B)^2}{B^2}\right).
   \tag{4}
   $$

## Details

### 1. Finite approximation

Revealing output boundaries between length-$n$ blocks gives a product
channel whose total mutual information is at most the sum of their
individual maxima, even for correlated inputs. Conversely use independent
maximizers and charge the entropy of the vector of lengths for losing those
boundaries. Dividing by input length and passing to the limit gives
$$
J_n(p)-H(\operatorname{Bin}(n,p))\le nC(p)\le J_n(p).
\tag{5}
$$
Existence of the information rate also follows by subadditivity of $J_n$.
For $0<a<1$, thin first at retention $a$, then at $p$. Given the
intermediate length $M\sim\operatorname{Bin}(n,a)$, independent of the
input, data processing gives $J_n(ap)\le\mathbb E J_M(p)$, with $J_0=0$.
Since $J_k(p)/k\to C(p)$ and $J_k(p)\le kpB$, division by $n$ gives
$C(ap)\le aC(p)$ (the contribution from bounded $M$ vanishes).
Thus $\ell=\inf_{0<p<1} C(p)/p$ and the upper bound in (1) follows.

For an arbitrary prior on a word $X$ of length $n$, replace each letter by
an independent $\operatorname{Pois}(\lambda)$ number of copies, keeping
their order. Call the result $Y$, with length $K$ of mean $n\lambda$.
Then
$$
I(X;Y)-H(K)\le n\lambda\ell.
\tag{6}
$$
Indeed, repeat each input letter $b$ times and retain each copy with
probability $\lambda/b$ for integers $b>\lambda$. Apply (5) to the resulting
$nb$-letter block, using this particular prior for the lower bound.
The binomial counts converge jointly to the independent Poisson counts.
The mutual informations converge by truncating at output length $R$,
since lengths are independent of $X$ and the omitted information is at
most $nB\Pr(K_b>R)$ for the binomial total $K_b$. Its entropy also
converges, since the mass at $j$ is bounded by $(n\lambda)^j/j!$ and
$-v\ln v\le 2\sqrt v$. This proves (6).

Let $W$ keep one copy per nonempty cell of $Y$, where a cell corresponds
to one input position. Then $W$ is the ordinary deletion output at
retention $p=u(\lambda)$. Given $W$, the positive multiplicities are
independent of $X$ with the zero-truncated Poisson law. Hence
$$
I(X;W)-n\lambda h(r(\lambda))\le I(X;Y)\le I(X;W).
\tag{7}
$$
For the lower bound mark in $Y$ every position continuing the preceding
cell. The mask recovers $W$ and has mean weight $n(\lambda-p)$. Given $K=k$
its entropy is at most $k h(\mathbb E[\text{weight}\mid K=k]/k)$ by
subadditivity and concavity, zero for $k=0$. Average with weights
$k\Pr(K=k)/(n\lambda)$ and use concavity again.

Apply (6) and (7) to a maximizing prior for $J_n(p)$, then let $n$ grow
at fixed $p$. The entropy of a nonnegative integer of mean $z$ is at most
$\ln(e(z+1))$ by comparison with a geometric law. This gives
$\ell\ge C(p)/\lambda-h(r(\lambda))$, proving (1) by (5).
The width is bounded above by
$$
B r(\lambda)+h(r(\lambda))+\ln(e(np+1))/(n\lambda).
$$
Here $0\le r(\lambda)\le p$ since $\lambda\le p/(1-p)$.

For an explicit algorithm, increase $m\ge2$ until
$B/m+h(1/m)+\ln(e(m+1))/m$ is below half the desired tolerance in nats.
At $p=1/m$, $n=m^2$, enumerate the rational channel rows by deletion masks.
On a grid of input probabilities with denominator $D$, rounding down and
distributing leftover units gives total variation at most $v=q^n/D$.
Take $v<1/2$. With $M=\sum_{j=0}^n q^j$, the grid maximum misses $J_n$
by at most $h(v)+2v\ln M$. Indeed the output laws admit a coupling
with mismatch at most $v$, costing at most $h(v)+v\ln M$ in entropy,
and the row entropy average changes by at most $v\ln M$. Increase $D$
and enclose the finite logarithms to make the extra width after division
by $np$ smaller than the remaining tolerance, using $0\ln0=0$.
All comparisons can use strict rational upper bounds with slack.

### 2. Large alphabets

#### A repetition construction

For any $s>0$ take independent uniform input letters and Poisson copies
of mean $s$. Given its length, $W$ is uniform, so
$I(X;W)\ge nu(s)B-nh(u(s))$ by charging the occupancy mask.
To recover $W$ from $Y$ it suffices to flag starts of occupied cells
whose letter coincides with that of the preceding occupied cell. All
other starts are visible. The expected number of flags is at most
$nu(s)/q$, since the surviving letters are independent uniform given
their number. Since $h$ increases up to $1/2$, the mask argument in (7) costs at most $ns h(1/q)$.
Use (6) and let $n\to\infty$ to obtain
$$
\ell\ge B-f(s)-h(1/q).
\tag{8}
$$

#### Converse setup and order entropy

Fix $t>0$ and take $n$ cells of Poisson mean $t/n$ with any input law.
It suffices to bound $I(X;Y)/t$ from above uniformly in $n$. Indeed, use
a maximizing deletion prior at $p=u(t/n)$ in (7) and (5). The resulting
lower bound $nC(p)/t-h(r(t/n))$ tends to $\ell$.

Condition for now on a fixed input word. Regard its cells as intervals of
length $t/n$ sampled by a rate-one Poisson process. For each present
letter $a$ let $x_a$ be its total interval length. Its output count $N_a$
is Poisson of mean $x_a$, independently across letters. Put $N=(N_a)_a$.
Use only letters present in the input in all sums over $a$.
Let $S_a$ be the number of maximal output runs of $a$ beyond its first,
zero if absent. Expectations in the next inequality are at the fixed input.
We need the following lower bound on the extra entropy of the order,
$$
H(Y\mid N,X=\text{fixed word})\ge
\sum_a \frac{e^{-x_a}}{2x_a}\mathbb E S_a.
\tag{9}
$$

For each letter $a$, draw two independent uniform points on its set
of intervals. Let $P_a$ be the probability that some sample of a
different letter falls strictly between them, averaged over those
points and the other letters' processes. Every extra run supplies at
least one pair of $a$ samples separated in this way. Conditional on
$N_a$, the unordered sample locations are independent uniform points
on that set, independent of the other processes. Therefore
$$
\mathbb E S_a\le \mathbb E\binom{N_a}{2}P_a=x_a^2 P_a/2.
$$

Independently color each **letter** a landmark with probability $1/2$.
Given $N$, reveal the coloring and all sample locations of landmark
letters, which can only decrease conditional entropy. For every
nonlandmark letter occurring exactly once, $Y$ specifies its gap among
the landmark samples by counting the landmark letters before it.
Conditional on the revealed information and counts, these gap indices
are independent. The entropy of a gap index with probabilities $w_i$
is at least $1-\sum_i w_i^2$, by $-\ln w\ge1-w$. This is the probability
that two fresh locations of that letter fall in different gaps.

Given that $a$ is a nonlandmark and $N_a=1$, this last probability
averaged over the other counts, locations and colors is at least $P_a/2$.
Whenever there is an intervening sample of another letter, its first
such letter is a landmark with probability $1/2$. The event that $a$
is a nonlandmark singleton has probability $x_a e^{-x_a}/2$.
Summing gives at least $\sum_a x_a e^{-x_a}P_a/4$, proving (9).

#### Bounding output entropy by run lengths

From now on let $B\ge1024$, $t=q^{1/40}$, $s$ as in (2), and set
$$
Z=e^s-1,\qquad A=B+\ln Z,\qquad D=2\ln t-\ln Z.
$$
For a word $y$ of length $k$, assign weight $Q_k(y)$ by multiplying
the following factors for each maximal run of length $j$.

- Use $P_s(j)=s^j/(j! Z)$ for the length.
- Use $1/q$ for a letter new to the word and $t^{-2}$ for one seen in an earlier run.

For each fixed composition of $k$ into lengths, summing the letter
weights successively costs at most $(1+k/t^2)^k$, since at each step
there are at most $k$ old letters. The products of length probabilities
sum to at most one over compositions of $k$, since strictly positive
independent increments with law $P_s$ hit $k$ at most once. For $k=0$
use the empty product. Thus $\ln\sum_y Q_k(y)\le k^2/t^2$.
By nonnegativity of divergence to the normalized weights,
$$
H(Y)\le H(K)+\mathbb E[-\ln Q_K(Y)]+(t^2+t)/t^2.
\tag{10}
$$

If a letter occurs $j>0$ times, its contribution to $-\ln Q_K$ is
at most $B-\ln P_s(j)+D S_a$. In fact splitting $j$ into several runs
adds $2\ln t-\ln Z$ per extra run and replaces $\ln(j!)$ by a sum
of log factorials no larger than $\ln(j!)$. For $N_a$ Poisson of
mean $x=x_a$, subtracting the count entropy from the unsplit cost gives
$$
\begin{aligned}
\mathbb E[\mathbf1_{N_a>0}(B-\ln P_s(N_a))]-H(N_a)
&=u(x)A+x(\ln(x/s)-1)\\
&=x(B-g_s(x)),\\
g_s(x)&=1-\ln(x/s)+B-A u(x)/x .
\end{aligned}
\tag{11}
$$
The indicator means the entire cost is zero at count zero. Both
expectations of log factorials cancel. Since the counts are functions
of $Y$, (9) and (11) imply that, for this input, the expected negative
log weight minus the row entropy is at most
$$
\sum_a x_a(B-g_s(x_a))+
\sum_a \left(D-\frac{e^{-x_a}}{2x_a}\right)\mathbb E S_a .
\tag{12}
$$

#### Scalar minimization and error

Write $r(x)=\int_0^1(1-e^{-vx})\,dv$. Thus
$e^{-x}/2\le r'(x)\le1/2$, and $x r'(x)$ is strictly increasing on
$(0,1]$ by differentiating under the integral. On $[2/B,3/B]$,
$2/B\le e^x-1<1$, so $B+\ln(e^x-1)$ lies between $0.99B$ and $B$
(use $\ln B/B<0.01$). The left side of (2) is strictly increasing
there, below one at $2/B$ and above one at $3/B$ by these estimates.
Also $0<D\le0.06B$ and $A-D\ge0.93B$.

For $0<x\le8/B$ the coefficient of $\mathbb E S_a$ in (12) is
nonpositive since $e^{-8/B}B/16>0.06B$. On $(0,1]$,
$x g_s'(x)=-1+A x r'(x)$ changes sign from negative to positive at
$s$. Hence $g_s(x)\ge g_s(s)=f(s)$ there, using
$h(u(s))=s-u(s)\ln Z$.

For $8/B\le x\le t$, use instead
$\mathbb E S_a\le\mathbb E(N_a-1)_+=x r(x)$ and drop the order
entropy for this letter. The needed inequality is
$$
g_s(x)-D r(x)-g_s(s)
=(A-D)r(x)-\ln(x/s)-A r(s)\ge0.
\tag{13}
$$
At $8/B$ the right side is at least
$0.93B(4/B-64/(6B^2))-\ln4-3/2>0$,
by $x/2-x^2/6\le r(x)\le x/2$. Up to $1$ its derivative times $x$
is at least $0.93B(8/B)/(2e)-1>0$. From $1$ to $t$ it is bounded
below in value by $0.93B/e-B/40-\ln B-3/2>0$, since $r(1)=1/e$.

Consequently (12) is at most $t(B-f(s))$ for every input. Average over
the prior, use (10), divide by $t$, and apply the converse setup and
$H(K)\le\ln(e(t+1))$. This proves (3) together with (8).

Finally (2) gives $s=2/B+O((\ln B)/B^2)$ since $r'(s)=1/2+O(s)$
and $\ln Z=-\ln B+O(1)$. The identity $h(u(x))=x-u(x)\ln(e^x-1)$
gives $f'(x)=(B+\ln(e^x-1))r'(x)-1/x$, so $f'(s)=0$ and
$f''=O(B^2)$ on $[2/B,3/B]$. Replacing $s$ by $2/B$ thus costs
$O((\ln B)^2/B^2)$. Substitute
$$
r(x)=x/2-x^2/6+O(x^3),\qquad
h(u(x))/x=1-\ln x+(x/2)(\ln x-1)+O(x^2|\ln x|)
$$
to get (4). The errors in (3) decay faster than any inverse power of $B$.

## Verification

The arguments above are analytic. As a separate finite check I ran this
Python 3 code. It exhausts all ternary output words through length eight.
It checks the pair charge in (9), the coloring factor for separated
pairs, the factorial comparison in (11)–(12), and the weight sum before
(10) with $t=4$ and a rational length law proportional to $1/j!$ on
$1,\ldots,8$. These combinatorial checks do not evaluate capacity or
certify the entropy inequalities.

```python
from fractions import Fraction as F
from itertools import combinations, groupby, product
from math import factorial, prod

Z = sum(F(1, factorial(j)) for j in range(1, 9))
for k in range(9):
    total = 0
    for y in product(range(3), repeat=k):
        runs = [(a, len(list(g))) for a, g in groupby(y)]
        seen = set()
        weight = F(1)
        for a, j in runs:
            weight *= F(1, 16 if a in seen else 3) / (factorial(j) * Z)
            seen.add(a)
        total += weight
        for a in seen:
            lengths = [j for b, j in runs if b == a]
            assert prod(map(factorial, lengths)) <= factorial(y.count(a))
            pairs = 0
            for i, j in combinations([i for i, b in enumerate(y) if b == a], 2):
                between = set(y[i+1:j]) - {a}
                if between:
                    pairs += 1
                    hits = sum(not c[a] and any(c[b] for b in between)
                               for c in product(range(2), repeat=3))
                    assert hits >= 2
            assert pairs >= len(lengths) - 1
    assert total <= (1 + F(k, 16)) ** k
```

### Literature and novelty check

I checked Dalai's binary limit and finite-block argument, the published
fragmentation bound of Rahmati and Duman (Theorem 2), Tavakoli, Nguyen
and Bose (Theorems 1 and 4), and Aghajan and Duman (Theorem 2 and
Corollary 6). Searches included “q-ary deletion channel capacity large
alphabet high deletion limit”, “deletion channel log log capacity
repetition large alphabet”, and “Poisson large alphabet deletion channel
capacity run length”. I also checked the two related binary attempts
linked below. I make no priority claim for computability. In particular
(7) adapts the mask argument in the earlier binary grid comparison.

The fragmentation bound gives $L(q)\le\log_2 q-1+L(2)$ for even $q$,
a constant guaranteed loss. The uniform-input sandwich has lower end
$pB-h(p)$ in nats, vacuous after division by $p$ as $p\downarrow0$.
The Poisson equivalence concerns the binary alphabet. I found no
matching divergent loss or power-accuracy repetition formula in those
sources. The proposed advance is (3), especially the order entropy
estimate (9) that permits it.

## Dead ends

Ignoring order given the counts would remove the negative term
$-e^{-x_a}/(2x_a)$ from (12). Bounding every split by the excess count
would then subtract $D r(s)$ even at the proposed optimum, a loss
tending to $1/20$ with this choice of $t$. That argument misses even
the constant term. The random landmarks remove this cost for the small
masses that matter.

Equation (1) has exponential input alphabet size in $m^2$ even before
the grid search. It supplies neither an efficient numerical estimate
nor a closed form for $L(4)$. The large-alphabet guarantee (3) does
not apply to four letters. Exact capacity at fixed deletion probability
also remains open.

## References

- M. Dalai, [A new bound on the capacity of the binary deletion channel with high deletion probabilities](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf), ISIT 2011.
- M. Rahmati and T. M. Duman, [Upper bounds on the capacity of deletion channels using channel fragmentation](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), IEEE Trans. Inf. Theory, 2015.
- H. Tavakoli, T. Nguyen and B. Bose, [Combinatorial capacity bounds for the q-ary deletion channel](https://arxiv.org/html/2607.19559v1), arXiv, 2026.
- A. Aghajan and T. M. Duman, [Lower bounds on deletion channel capacity in the high-deletion regime via channel composition](https://arxiv.org/html/2611.36585v1), arXiv, 2026.
- Related binary attempts [2026-12-02-codex-sync-highd.md](../deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md) and [2026-12-03-codex-scheduled.md](../deletion-channel-high-d-limit/2026-12-03-codex-scheduled.md).
