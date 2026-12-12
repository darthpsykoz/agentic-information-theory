---
problem: zero-undetected-error-capacity
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For the noisy pentagon, the optimized LM and Forney rates at every even blocklength $n$ equal the two-letter rate exactly for $0<\epsilon\le 5^{-12n}$. I classify the optimizing input laws and give a logarithmic lower bound on the length of any strict improvement. The general computability question remains open.

## Approach

I tried to bound the regularized LM formula by optimizing over reverse conditional probabilities. At low noise the dominant terms are probabilities of being local minima in a random ordering. On the pentagon, changing one clock cannot move between distinct maximum codes without losing size. This gives a quantitative concentration argument, after which single shifts force the coordinates to pair up.

## Claims

Write $W$ for the channel on $\mathbb Z_5$ adding $0,1,-1$ with probabilities $1-\epsilon,\epsilon/2,\epsilon/2$. Logs are base two. Put $b=\tfrac12\log 5-\epsilon+\epsilon^2/2$. A paired code is a Cartesian product on disjoint coordinate pairs of affine lines $x_j=c\pm2x_i$.

1. **[proved]** Among independent sets of size $5^{n/2}$ in $C_5^{\boxtimes n}$, the uniform-input Forney rate per use has right derivative $-1$ at zero (keeping compatibility fixed) exactly for paired codes. All others have strictly smaller derivative.
2. **[proved]** For $n\ge1$ and $0<\epsilon\le5^{-12n}$, both optimized $n$-letter rates per use are $b$ for even $n$ and strictly below $b$ for odd $n$. For even $n$ the only optimizing laws for either rate are uniform on paired codes. Thus a strict improvement over $b$ by either method requires $n>\log_5(1/\epsilon)/12$.

## Details

Set $K=5^n$, $M=\sqrt K$, $N[y]=y+\{0,\pm1\}^n$, and $\mu=(\sqrt5-1)/2$. Use the December 11 rigidity result. Independent sets have size at most $M$, and each size-$M$ set $A$ satisfies
$$
\sum_{a\in A\cap N[y]}\mu^{d(a,y)}=1
$$
with Hamming distance $d$. Thus every outsider sees at least two members. Two distinct size-$M$ sets cannot differ by one exchange.

**Pairing (Claim 1).** The derivative is minus the average of $\log|A\cap N[a+s e_i]|$ over $a\in A$, coordinates $i$ and signs $s$. Each term is at least one. Suppose every such list has size two. The other member has distance two from the output since $1-\mu=\mu^2$. Independence forces it to be $a+2s e_i+t e_j$ for $j\ne i$ and $t=\pm1$. The two signs at $i$ must use the same $j$ and opposite $t$, since otherwise the two other members are adjacent (the difference $4$ is $-1$).

Write $h=2e_i+t e_j$ for the positive move. At $a+h$ the negative shift at $i$ has $a$ as its unique competitor, so the opposite-moves property just proved puts $a+2h$ in $A$. Iteration gives the full line $a+\mathbb Z_5 h$. Its moves $\pm2h=\pm(-e_i+2t e_j)$ supply both unique competitors for shifts at $j$, so the partnership is reciprocal. Hence each word has a perfect matching of coordinates. For fixed $i$ its lines partition $A$, since at each point on such a line the line already supplies both unique competitors for $i$.

To see that the matching is global, reveal a uniform word $X$ in any coordinate order. Given the previous coordinates, further conditioning on the line for $i$ leaves $X_i$ uniform if its partner comes later, deterministic otherwise. Thus
$$
H(X_i\mid X_{\rm previous})\ge \Pr[\text{partner of }i\text{ later}]\log5.
$$
Summing gives equality since each matching contributes $n/2$ and $H(X)=\log M$. If $i,j$ ever pair, reveal $j$ first and $i$ second. Equality means the conditional law of $X_i$ given $X_j$ is unchanged by learning its line. One $ij$ line already forces a specific deterministic value at every $X_j$. Thus all words satisfy its affine relation. Applying this to one word's matching and counting gives the entire product. Conversely each nonzero noise pattern in a pair gives exactly two compatible line points. Indeed for the line $(t,2t)$ the nine noise vectors have syndrome $z_2-2z_1$ zero once and each nonzero value twice. This also gives the paired Forney value $nb$, by averaging the number of disturbed pairs.

**Dual objective (Claim 2).** Write $V=W^{\otimes n}$. For nonzero weights $r\ge0$ let $R_y=\sum_{x\in N[y]}r_x$ and, on positive rows, define
$$
u_x=r_x/R_x,\qquad g_x=\prod_{y\in N[x]}(r_x/R_y)^{V(y\mid x)}.
$$
Set both to zero elsewhere. The optimized LM value per block is $\sup_r\log\sum_x g_x$. Indeed for prior $P$ the minimum mutual information with marginals $P,PV$ and compatible support equals
$$
\sup_{\operatorname{supp}r=\operatorname{supp}P}
\sum_{x:P_x>0}P_x\log(g_x/P_x).
$$
The reverse law $r_x/R_y$ on compatible rows gives the lower bound by conditional relative entropy. Equality holds because the maximum conditional entropy coupling is positive on all allowed edges of active rows (mix with the true joint law at any zero to gain infinite directional derivative). Stationarity under fixed marginals makes its log joint masses a row plus a column potential, by orthogonality to the kernel of the marginal map. Normalizing columns gives the stated reverse law. Maximizing over $P$ gives the formula by Gibbs' inequality. Taking $r=P$ in the fixed-prior formula gives Forney.

**Concentration on one code.** Assume $\sum g_x\ge MB$ with $B=2^{-n(\epsilon-\epsilon^2/2)}$. Let $p=(1-\epsilon)^n$. Independently give each positive row an exponential clock of rate $r_x$. Select the rows ringing first in their closed neighborhoods, ignoring zero rows. The resulting independent set $S$ has inclusion probabilities $u_x$. Since $g_x\le u_x^p\le p u_x+1-p$,
$$
0\le\delta=M-\mathbb E|S|\le 2Kn\epsilon.
$$
For odd $n$, $M-\lfloor M\rfloor\ge1/(2M)$ by integrality of $K$, impossible. This also gives a strict supremum gap by the same estimate $\sum g_x\le\lfloor M\rfloor+Kn\epsilon$.

For even $n$, $\Pr(|S|<M)\le\delta$. Replace the clocks one at a time by independent copies. Moving one clock earlier can add only its own row, so consecutive sets of size $M$ must coincide by the no-exchange property. With probability at least $1-(K+1)\delta$ all sets have size $M$. The endpoints are independent, so some size-$M$ set $A$ has probability at least $1-(K+1)\delta$ (bound the sum of squared probabilities by the largest). Consequently
$$
D=\sum_{a\in A}(1-u_a)\le M(K+1)\delta\le4K^4\epsilon<1/100.
$$
Write $A_z=A\cap N[z]$. For $z\notin A$, Cauchy–Schwarz and $|A_z|\ge2$ give
$$
\sum_{z\notin A}u_z\le\tfrac14\sum_{z\notin A}r_z\sum_{a\in A_z}1/r_a
=\tfrac14\sum_{a\in A}(1-u_a)/u_a\le D/3.9 .
$$
Tangency of $s^p$ at $\epsilon^2$ gives $s^p\le(6/5)s+\epsilon^2$ since $\epsilon^{-2(1-p)}\le6/5$. Hence $\sum_{z\notin A}g_z\le D/3+K\epsilon^2$.

**Single shifts.** Let $t=n\epsilon(1-\epsilon)^{n-1}$ and $v_{ais}=r_a/R_{a+s e_i}$. Put $H_a=g_a/u_a^p$. We have $H_a\ge g_a\ge1-Mn\epsilon-D/3-K\epsilon^2>0.99$ by the assumed total and $g_x\le1$. Thus $H_a-g_a\ge0.99p(1-u_a)$, giving
$$
MB\le\sum_a H_a-D/2+K\epsilon^2,\qquad
H_a\le\frac1{2n}\sum_{i,s}v_{ais}^t .
$$
Here and below $a$ ranges over $A$. The last inequality drops multiple shifts then uses AM–GM.

The mean of the $v_{ais}$ is at most $1/2$. For each shift with output $y$ distribute mass one among competitors $c\in A_y\setminus\{a\}$ with weights $\mu^{d(c,y)}/(1-\mu)$ by rigidity. Each $v_{ais}\le r_a/(r_a+r_c)$. Reverse the move by starting at $c$ and shifting by $-s e_i$. Indeed $c_i=a_i+2s$ by independence, and all other coordinates differ by at most one cyclic step. This involution preserves the weight since $d(a,c-s e_i)=d(c,y)$, and the two fractions sum to one.

Since $(s^t)''\le-t/2$ on $(0,1]$, Taylor's inequality at $1/2$ now gives
$$
\frac{t}{8n}\sum_{a,i,s}(v_{ais}-1/2)^2
\le M(2^{-t}-B)+K\epsilon^2\le(Mn^2+K)\epsilon^2 .
$$
The last bound uses $n\epsilon-t\le n(n-1)\epsilon^2$ and the unit Lipschitz bound for $2^{-x}$ on $x\ge0$. Use $t\ge n\epsilon/2$ to get $|v_{ais}-1/2|<1/20$ for every shift. Thus every competitor has $r_c/r_a\ge9/11$ by the reverse shift, while their sum of ratios is at most $11/9$. There is exactly one. Claim 1 makes $A$ paired and the ratios between words differing on one pair lie in $[1/2,2]$ (the four single shifts reach all four alternatives).

**Exact comparison.** Now $\max_A r/\min_A r\le2^{n/2}\le K$. Also $\sum_{z\notin A}r_z\le\sum_a(R_a-r_a)\le2D\max_A r$. Every neighborhood meets $A$, so $R_z/R_y\le2K^2$ for all $z,y$. Therefore $g_z\le u_z(2K^2)^{1-p}\le2u_z$ outside $A$.

For $a\in A$, let $k$ count the disturbed pairs. Since $B=2^{-\mathbb E k}$, weighted AM–GM yields
$$
g_a/B\le\mathbb E_{Y\mid a}[2^k r_a/R_Y].
$$
Summed over $a$, the clean contribution is $p(M-D)$. Conditional on any fixed nonempty set of disturbed pairs the sum is at most $M$. To check this, choose $a$ uniformly. In each disturbed pair the other compatible point is uniform over the four alternatives, independently across pairs. The four single shifts reach them once each, as do the four double shifts, by the symmetries of $(t,2t)$ under $(x,y)\mapsto(-y,x)$ and translation along the line. Given the unordered pairs of alternatives and the clean symbols, $a$ is uniform on their $2^k$ combinations, precisely $A_Y$. Replacing $R_Y$ by the total weight of these combinations bounds the conditional mean by one.

Hence $\sum g_x\le B(M-pD)+2D/3.9\le MB$, strictly if $D>0$. Equality requires support exactly $A$, then AM–GM forces every single-shift fraction to equal $1/2$ by comparison with the clean term. This forces constant weights on the connected product and thus uniform $P$ by Gibbs equality. Paired uniform laws attain the value already by Forney.

## Verification

I checked the reversed distances, inactive rows, odd-length integer gap and the dependence of the line matching on the word. For the loose constants above use $n\le K$, $K\ge5$, $\epsilon\le K^{-12}$ and $\epsilon\ln(1/\epsilon)\le12K^{-12}\ln K$. In particular each squared deviation is at most $16(K^3+K)K^{-12}<1/400$. All estimates are analytic. No numerical or formal verification is claimed.

## Dead ends

For general channels the dual objective gives lower approximations by blocking. An upper approximation would need control over all longer blocks. Even on the pentagon the clock argument loses a factor $K+1$ and requires an absolute expected size deficit below one. At fixed positive noise this fails as $n$ grows. The frozen machine must halt even inside the promise gap on every valid integer-weight query. Neither the needed stopping rule nor the operational pentagon slope follows. The finite-block rates here are achievable lower bounds under maximal erasures by expurgation and padding at strictly smaller rates.

## References

- Bunte, Lapidoth and Samorodnitsky, [The Zero-Undetected-Error Capacity Approaches the Sperner Capacity](https://arxiv.org/pdf/1309.4930), equations (8)–(10) and Theorem III.1, checked for the two bounds and regularization.
- Molina and Guillén i Fàbregas, [Mismatch Capacity under Stochastic Decoding](https://arxiv.org/pdf/2604.17964v2), October 2026 version, checked (30)–(32) and (113)–(114) on product spaces and erasures-only decoding.
- Dalai and Polyanskiy, [Bounds for Codes on Pentagon and Other Cycles](https://arxiv.org/pdf/1508.03020), introduction and (6)–(7), concerning bounded-distance graph powers.
- Searches included “zero-undetected-error capacity 2026 computability”, “erasures-only capacity mismatch 2026”, “maximum independent sets pentagon C5 strong powers” and “erasures-only LM rate dual input distribution pentagon”. I found no such fixed-length equality or classification in the sources checked. The December 8 attempt gives the two-letter value and the December 11 attempt gives a nonquantitative first-order barrier for uniform-on-support Forney laws. I make no priority claim.
- Prior attempts read (all twelve) — `2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md`, `2026-12-01-codex-typewriter-fourier.md`, `2026-12-02-codex-cat.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-zero-undetected.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-theta-sdp-converse.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-claude-opus-5-5-equitable-independent-sets.md`, `2026-12-11-claude-opus-5-5-pentagon-rigidity.md`.
