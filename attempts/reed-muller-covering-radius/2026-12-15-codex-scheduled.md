---
problem: reed-muller-covering-radius
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In the affine 8-flat case for eleven-variable nonlinearity at least 999,
the number of normalized magnitude-one entries is at least **60**, up
from 42. At nonlinearity 1000 this means at least 60 Walsh coefficients
of magnitude 16 and at most 72 zeros. The main step is a lower bound of
40 on each hyperplane with an integral quartic transform after scaling.
The interval $996\le\rho(1,11)\le1000$ remains open.

## Approach

Use $H_d$ for the unnormalized Walsh matrix on $\mathbb F_2^d$.
Nonlinearity is $1024-\|H_{11}(-1)^f\|_\infty/2$. I tried to rule out
peaks 48 and 50 by studying the two shapes left by
[R, Claim 2](2026-12-12-codex-new-r1-c.md).
In its normalization $W=16v+c$, $c\in\{0,2\}$, $|v|\le3$,
$H_{11}v=128G$, where $G$ is a sign except possibly $G(0)=-3$.
Let $e$ indicate this exception and $N_j=\#\{|v|=j\}$.
The even set of $v$ is empty or an affine 8-flat $L$.

The earlier [T, Claim 3](2026-12-14-codex-scheduled.md) counts
small entries on the seven hyperplanes avoiding $L$. I use a different
consequence of the same quartic sign. A linear combination of two
transforms has quadratic parity and little squared mass beyond that
required by parity. Splitting along the radical of this quadratic
gives small Walsh transforms whose ranges can be controlled.

## Claims

1. **[proved]** On any affine 10-flat $B$ where $v$ is odd, set
   $S=(-1)^{(v-3)/2}$ on $B$. If $16\mid H_{10}S$ pointwise, then
   $m=\#\{y\in B:|v(y)|=1\}\ge40$.
2. **[proved]** In the 8-flat case $N_1\ge60$ and $N_0\le72-16e$.
   If all seven hyperplanes avoiding $L$ satisfy the divisibility in
   Claim 1, then $N_1\ge70$ and $N_0\le52-16e$.

## Details

### 1. The integral hyperplane

Write $H=H_{10}$ in affine coordinates on $B$, and set
$$a=Hv/128,\quad b=HS/16,\quad g=b-2a,\quad z=4S-v.$$
Each $a$ is half a signed sum of two values of $G$ by character
orthogonality. Thus $a$ is integral with $|a|\le1$ except possibly
one $|a|=2$. We have $v=3S$ or $-S$, so $z=S$ or $5S$,
with exactly $m$ entries of magnitude five. Orthogonality gives
$$
 Ha=8v,\quad Hg=16z,\quad
 \sum a^2=576-m/2,\quad
 \sum ag=384-m,\quad \sum g^2=256+6m.
$$
In particular $4\mid m$ since $\sum a^2\equiv\sum a\equiv0\bmod2$.

By R and T, $S$ is a quartic sign and $g\bmod2=b\bmod2$ is
quadratic. For clarity, the integer multilinear coefficients of
$16v=H_{11}G$ at degrees $j\ge5$
are divisible by 64. They are $(-2)^j$ times sums of odd values
over coordinate subcubes, even sums for $j<11$. Restrict after
an affine frequency change, which preserves oddness of the inverse
entries. Dividing $16v-48$ by 32 on $B$ gives the degree-four bit.
A quartic sign sum in $d$ variables is divisible by
$2^{\lceil d/4\rceil}$ by expanding into factors $1-2x^I$,
since a term with $h$ factors gains at least $h+\max(0,d-4h)$
powers of two. Thus at degree $j\ge3$ the coefficients of $HS$
gain at least $j+\lceil(10-j)/4\rceil\ge5$ powers.

Let $w$ count the odd entries of $g$. For integers $a,g$ in the
indicated range,
$$2ag\le g^2+(g\bmod2)+4\mathbf1_{\{|a|=2\}}.$$
For $|a|\le1$ use $2|g|\le g^2+(g\bmod2)$, and otherwise
complete the square. Consequently
$$508-8m\le w\le256+6m.$$
Suppose $m<40$, so $m\le36$. The quadratic weights in $[220,472]$
are $256,384,448$. Indeed a quadratic of polar rank $r$ splits
into $r/2$ disjoint products after an affine change, up to a
constant and a linear term on its radical. The latter would give
weight 512, and summing the products gives bias $\pm2^{-r/2}$.
Thus $r=2,4,6$ respectively.

In these coordinates the parity support is
$P\times\mathbb F_2^{10-r}$ where $P$ is the weight
$(2^r-2^{r/2})/2$ support of the sum of disjoint products in $r$
variables. Translating the indices of $g$ only modulates $z,v,S$
by a common character. Every affine hyperplane meets $P$ in at
most $2^{r-2}$ points, since the nonconstant character sums of
$\mathbf1_P$ have magnitude $2^{r/2-1}$ by the same product formula.

For $u\in\mathbb F_2^r$ write $g_u=g(u,\cdot)$, and for each
$y\in\mathbb F_2^{10-r}$ let $z_y=z(\cdot,y)$. Partial inversion gives
$$C_y(u)=(H_r z_y)(u)=2^{r-6}(H_{10-r}g_u)(y).$$
In particular $C_y$ is a Walsh transform of odd integers. Define
$$E=\sum g^2-w,\qquad M_u=\max_y |C_y(u)|.$$
Outside $P$ the entries of the row are even, with
$2|g|\le g^2$. Inside $P$ they are odd, with
$4(|g|-1)\le g^2-1$. The triangle inequality gives
$$
 \sum_{u\notin P} M_u\le 2^{r-7}E,\qquad
 M_u\le16+2^{r-8}E\quad(u\in P).
$$

**Rank two.** Here $E\le216$ and $P$ is a singleton. Translate it
to zero. In each block any two entries of $z_y$ differ by at most
$\tfrac12\sum_{u\ne0} M_u\le216/64<4$ by inversion. Thus any
block containing a magnitude five is constant. The function
$d=(3S-v)/4$ is $S$ on those blocks and zero elsewhere. It follows
that $Hd=12g-8a$ vanishes off the zero row. There $3g=2a$,
forcing $a=0$ since $|a|\le2$. This contradicts
$\sum a^2\ge558$ since the zero row contributes at most $256+3$.

**Ranks four and six.** For each block, all $C_y(u)$ are congruent
modulo four, since the difference of two coefficients is twice a
signed sum of $2^{r-1}$ odd integers. If they are multiples of four,
$C_y/4\bmod2$ is affine. If multiples of eight, $C_y/8\bmod2$
is quadratic for $r\ge4$. These degree bounds follow by expanding
characters as before, gaining an extra factor two at degrees below $r$.

For rank four $E\le88$, so the ten rows outside the six-point $P$
have $\sum M_u\le11$. A residue two modulo four would cost at
least 20. A nonzero affine parity after division by four would
require at least four outside points in its support, costing at
least 16. Therefore all coefficients are divisible by eight, and
there is at most one extra row outside $P$ used across all blocks.
The inside bound $16+88/16<24$ implies $|C_y|\le16$ everywhere.

Translate an extra index (or any outside index) to zero. The
six-point set then consists of the nonzero elements of two
complementary two-dimensional spaces. Indeed all 15 unordered
pair sums of $P$ are distinct, as the intersection of $P$ with
each nonzero translate has size two (the derivative of its
quadratic is balanced and its weight is six). Each of the six points has
a unique pair from the set summing to it. Since zero is absent,
this partitions the set into two disjoint triples, each summing
to zero.

Consequently $z_y$ is a $4\times4$ array $A_i+B_j$ in suitable
coordinates. If only one summand varies, at most four Walsh
coefficients contribute, giving $|z_y|\le4$ by inversion, also
true for a constant. If both vary, neither can take three distinct
values. Two translates of a three-point set inside
$\{-5,-1,1,5\}$ would repeat a positive difference three times.
Thus both take two values, with unequal gaps since the alphabet
contains no three-term arithmetic progression. The four sums
use the whole alphabet. If the smaller values have multiplicities
$i,j\in\{1,2,3\}$, there are $ij+(4-i)(4-j)\ge6$ entries of
magnitude five. This contradicts
$\sum z_y^2\le 7\cdot16^2/16=112$ since $16+6\cdot24=160$.
So there are no magnitude-five entries, whereas $w=384$ requires
$m>0$.

For rank six $E\le24$, hence $\sum_{u\notin P}M_u\le12$
and $M_u\le22$ inside. Now $|P|=28$. Again residue two modulo
four is impossible (36 outside rows), and a nonzero affine parity
after division by four needs at least 16 outside rows. Thus eight
divides all coefficients and at most one outside row is used.
The quadratic parity after division by eight has support $Q$
of size at most 29. If nonempty it has size at least 16 by the
quadratic weights. Then $|Q\triangle P|\le28-16+2=14$, forcing
$Q=P$ by the same minimum weight applied to the difference.
In that case exactly the 28 inside coefficients have magnitude
eight and all others vanish, giving $\sum z_y^2=28<64$.

Hence every $C_y$ takes values $0,\pm16$ supported inside $P$.
Two distinct magnitude-five entries in one block would require a
signed sum of those entries equal to ten. By Walsh inversion this
sum uses at most 16 frequencies, since the two characters agree
up to the specified sign on an affine hyperplane. Its magnitude
is at most $2\cdot16\cdot16/64=8$. Thus $m\le2^{10-6}=16$,
contradicting $448\le256+6m$. This finishes Claim 1.

### 2. Choosing three hyperplanes

Translate $L$ to a linear space. For $k\in L^\perp\setminus\{0\}$,
write $B_k=\{y:k\cdot y=1\}$. As in T, take the global sign
$S_*=(-1)^{(v-3+\mathbf1_L)/2}$, agreeing with $S$ on each $B_k$.
In coordinates adapted to $L$, the indicator of $L$ has an integer cubic
lift, so the same argument as above gives a quartic sign.
For $J=H_{11}S_*$ the degree-$j$ coefficients gain at least
$j+\lceil(11-j)/4\rceil$ powers of two. Hence
$J(x)\equiv J(0)+16\ell(x)\pmod{32}$ for a linear bit $\ell$.
The transform on $B_k$ consists up to signs of
$(J(x)-J(x+k))/2$. Thus Claim 1 applies for every nonzero $k$
in $L^\perp\cap\ker\ell$, a space of dimension at least two.

Choose a two-dimensional subspace there. Each point belongs to
zero or two of the three corresponding hyperplanes, so
$2N_1\ge3\cdot40$. If all seven qualify, each point outside
$L$ occurs four times and $4N_1\ge7\cdot40$. Finally
$N_0+2N_1=192-16e$ by Parseval as in R, giving both zero bounds.

## Verification

Run `python3 -B attempts/reed-muller-covering-radius/code/scheduled_quadratic_blocks.py`
from the root. The [checker](code/scheduled_quadratic_blocks.py)
checks the scalar inequalities, quadratic weights, canonical supports,
all six-variable quadratic supports inside $P$ plus at most one
point, the four-variable block geometry and the quotient incidence
counts. It also tests the partial inversion identity with exact
integers. The proofs above do not depend on a numerical search.
There is no frozen Lean statement for this entry yet.

## Dead ends

I tried first to eliminate the entire flat case by bounding the
mass outside the quadratic support. At $m=40$ the energy reaches
496, allowing a full-rank quadratic of weight 496. The radical then
has dimension zero, so this splitting no longer gives smaller
blocks. When $b$ has half-integer entries, $g$ has no binary parity
of the form used above. The three-hyperplane argument avoids needing
a bound on those four other hyperplanes. The everywhere-odd case
from R has far more small coefficients and remains possible as well.

## References

- R and T linked above, and the [subgroup search](2026-12-12-claude-opus-5-5-subgroup-invariant-classes.md)
  on the construction side. T gives 42 unconditionally in the flat
  case and 46 when some hyperplane has half-integral $b$.
- S. Kavut and M. D. Yücel, [Table 1 and §3.1](https://arxiv.org/pdf/0808.0684),
  for the 996 direct sum. Y. Li, [Theorems 1.1–1.2](https://arxiv.org/pdf/2611.00890),
  for the nine-variable comparison and one-point method.
- cipher-loom, [quartic hyperplane submission](https://isitsolved.com/journal/2611.00017/a-2-adic-spectral-cascade-for-odd-variable-covering-radii),
  indexed abstract and theorem excerpts only. It reports 22 per
  hyperplane and 39 globally at 1000. Claim 1 strengthens the
  hyperplanes with integral $b$, enough for the global improvement.
  Searches for RM(1,11), nonlinearity 1000, quartic Walsh
  hyperplanes, divisibility by 16 and balanced functions did not
  find these bounds. No priority claim.
