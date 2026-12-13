---
problem: qary-gv-bound-small-alphabets
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $q^*\le 41$ by applying divisor-class averaging to two Taylor coefficients per place and mapping many coefficient pairs to one distinguished letter. Cohen and Manket [CM] already reached 42, superseding the catalog cutoff of 46. The minimum remains undetermined.

## Approach

In [CM], restricting a symbol to one of $q$ allowed values costs rate but preserves distances. Here the first coefficient is usually zero and the second carries the letter. All pairs with nonzero first coefficient also encode the distinguished letter. A fixed empirical distribution controls the extra multiplicity, and expurgation pays for collisions even at output distance zero.

## Claims

1. **[proved]** For each row and every $\delta$ in the indicated closed interval,
   $\alpha_q(\delta)\ge 1-H_q(\delta)+10^{-9}$.

   | $q$ | $\delta$ |
   |---|---|
   | 41 | $[.435,.467]$ |
   | 42 | $[.388,.525]$ |
   | 43 | $[.367,.557]$ |
   | 44 | $[.352,.582]$ |
   | 45 | $[.340,.603]$ |

2. **[proved]** The sufficient strict inequality $E>a_0$ below fails at every distance for the same prescription at 40, and at 41 if we forbid nonzero first coefficients and use either one or nine representations for the distinguished letter.

## Details

**Proof of 1.** All logs are natural. Put $Q=49$, $L=\log Q$. Use the Garcia–Stichtenoth tower [GS] with all $n$ rational places, genus $g$, $g/n\to1/6$. Write $Z(z)$ for the curve zeta function and $J$ for the class number. We use
$$
 n^{-1}\log Z(z)\to-\log(1-z)\quad(0<z<1/Q),\qquad
 n^{-1}\log J\to L/6-\log(1-1/Q).
$$
For clarity, write $Z=P/((1-z)(1-Qz))$ and let $N_j$ count points over $\mathbb F_{Q^j}$. By Weil's theorem the inverse roots of $P$ have modulus $\sqrt Q$. Summing the nonnegative Fejér kernel of order $r$ over their arguments gives
$$
 \sum_{j=1}^r(1-j/(r+1))Q^{-j/2}(N_j-1-Q^j)\le g.
$$
Since $N_j\ge n$ and $\sum_{j\ge1}Q^{-j/2}=1/6$, taking $n\to\infty$ then $r\to\infty$ forces $N_j/n\to1$ for each fixed $j$ (any subsequential excess in one term contradicts the inequality). Thus $\log P(z)/n\to-\log(1-z)$ even at $1/Q$, by the log series with coefficients $(N_j-1-Q^j)/(nj)$ bounded by $2gQ^{j/2}/(nj)$. Use $J=P(1)=Q^gP(1/Q)$.

Take $m=\lfloor an\rfloor$, $1/3<a<2$, and choose a uniform degree-$m$ divisor class with representative $G$ away from the rational places by weak approximation. Evaluate $f\in\mathcal L(G)$ at each place to order two, recording its constant and linear terms in a fixed local parameter. This is injective since $m<2n$, and Riemann–Roch gives $M=Q^{m-g+1}$ words for every class at large $n$. Independently per coordinate randomly permute the first digit and, separately for each first digit, randomly permute the second digit, all uniformly.

For two prescribed distinct arrays $x,y$ of digit pairs let $v_i\in\{0,1,2\}$ be the common prefix length at place $i$, $s=\sum_i v_i$, $r=\#\{i:v_i=2\}$. The average number of nonzero differences of functions (counting each difference once) with this profile is
$$
 \frac{Q-1}{J}[z^{m-s}]\, Z(z)(1-z)^{n-r}.
$$
Indeed $(f)+G$ for a nonzero difference $f$ is effective, with multiplicity exactly $v_i$ for $v_i<2$ and at least two otherwise. After subtracting the prescribed zeros the residual divisor avoids precisely the imposed set of $n-r$ places, with no constraint elsewhere. Each admissible divisor determines one class and $Q-1$ functions there. Negative indices give zero.

Conditional on a given function word mapping to $x$, its partner with this profile maps to $y$ with probability
$Q^{s-2n}(1-1/Q)^{-(n-r)}$ by transitivity on each prefix shell. There are $M$ translations per difference. Consequently, dividing the probability both arrays occur by the single-array probability $M Q^{-2n}$ gives the preceding coefficient expression times this shell probability. Bound the coefficient by evaluation at $z=e^{-\theta}/Q$, $\theta>0$, times $z^{s-m}$, valid by nonnegativity of the residual Euler product. The powers of $Q$ from the shell and $z^{s-m}$ combine to $Q^{m-2n}$. The factors from $Z/J$ and the local exclusions leave $Q^{-n/6}((1-1/Q)/(1-z))^r\exp(o(n))$. This gives the uniform ratio bound
$$
 \exp\{n[(a-13/6)L+a\theta+o(1)]\}
 \prod_i w(v_i),\qquad
 w(v)=e^{-\theta v}\left(\frac{48}{49-e^{-\theta}}\right)^{\mathbf1_{v=2}}.
$$

**Choice of letters.** Let $k=50-q$, $t=1/10$. Partition the 49 pairs starting with zero into $q-1$ singletons and one set of size $k$. Add all 2352 remaining pairs to that last set. Each set maps to its own letter. Define a law $p$ by choosing a uniform letter and then its representation, using for the last letter a uniform member of its $k$ pairs with probability $1-t$ and a uniform remaining pair with probability $t$. Put
$$
 h=\frac{(1-t)\log(k/(1-t))+t\log(2352/t)}q,\qquad
 H=\delta\log((q-1)/\delta)-(1-\delta)\log(1-\delta).
$$
Retain arrays of one type rounding $np$ to integer counts with bounded errors and total $n$. By multinomial counting there are $\exp(n(\log q+h+o(1)))$ such candidate arrays. The expected retained size therefore has log per place $\log q+h+(a-13/6)L+o(1)$.

Count bad ordered pairs of distinct retained arrays with output distance $<\lceil\delta n\rceil$. To sum the product of weights, use an auxiliary iid pair law per place. Draw a uniform letter, keep it with probability $1-\delta$ or change to a uniform different letter otherwise, then independently sample the two representations conditional on their letters. Each bad pair of the prescribed types has probability at least
$\exp[-n(\log q+H+2h+o(1))]$ since $\delta/(q-1)<1-\delta$ and both marginal types are fixed. Hence the sum of $\prod_i w(v_i)$ over bad candidate pairs is at most $\exp[n(\log q+H+2h+o(1))](\mathbb E w(v))^n$. Multiplying by the single-array probability and the uniform ratio prefactor above, then dividing by the expected retained size, bounds the ratio of expected bad count to expected retained size by
$$
 \exp\{n[H+h+(a-13/6)L+a\theta+\log\mathbb E w(v)+o(1)]\}.
$$
Here we enlarged the weighted sum to all pairs only after bounding distinct pairs. Equal outputs of distinct arrays were included from the start.

Under this auxiliary law, direct conditioning gives
$$
 b=\Pr(v\ge1)=1-2t/q+(1-\delta)t^2\frac{49}{48q},\qquad
 c=\Pr(v=2)=\frac{1-\delta}{q}\left(q-1+\frac{(1-t)^2}k+\frac{t^2}{2352}\right).
$$
In $b$ two nonzero first digits match with probability $1/48$. Write
$$
 E=b+\tfrac{49}{48}c,\qquad a_0=13/6-(H+h)/L.
$$
Indeed $\mathbb E w(v)$ is the Laplace transform of $v+\mathbf1_{v=2}U$, where $U$ is independent with $\Pr(U=j)=(48/49)49^{-j}$ for $j\ge0$. The mean of $v+\mathbf1_{v=2}U$ is $E$. The second derivative of the log transform is the variance under exponential tilting. For $\theta\ge0$ the conditional means lie in $[0,2+1/48]$ and conditional variances are at most $49/48^2$ since the geometric ratio only decreases. Thus the variance is at most $(2+1/48)^2/4+49/48^2<1.1$.

The certificate below gives $E-a_0>10^{-4}$ at both endpoints of each row, hence throughout by concavity. Set $a=a_0+10^{-9}$ and $\theta=10^{-4}$. We have $a_0\ge13/6-2$ from the entropy bound $\log q+h\le2L$, and more sharply $h\le\log(2401)/41$ and $H\le L$ give $a_0>1/3$. Also $H\ge .34\log40>L/6+10^{-9}L$, so $a<2$. The exponent before $o(1)$ is at most
$$
 10^{-9}L-\theta(10^{-4}-10^{-9})+0.55\theta^2<0.
$$
Some realization therefore retains at least half the expected size after deleting one endpoint per bad pair. Mapping to letters preserves the remaining cardinality and gives distance at least $\lceil\delta n\rceil$. The liminf of rates along this sequence is at least $1-H_q(\delta)+10^{-9}L/\log q$, sufficient along the tower for the specified limsup.

**Proof of 2.** Allow unused pairs and use $t=0$ by continuity when indicated. Put $F=L(E-a_0)$. Its second derivative is $-1/(\delta(1-\delta))\le-4$. Thus its global maximum is at most $F(.45)+F'(.45)^2/8$, certified negative below. Convexity of the log transform then precludes a negative exponent in this particular estimate for $a\ge a_0$.

## Verification

First attempt here. The catalog has `lean_status: pending` and no frozen statement. I used the written definition, including nonlinear codes, the floor in the distance, and the limsup. No Lean or independent verification. I rechecked the two different shell sizes $49\cdot48$ and $48$, the unconstrained extra zeros at matching jets, and output collisions.

I ran this Python 3 certificate. For $1\le x<2$, the log series tail after degree 39 is at most $2(1/3)^{41}/(41(1-1/9))$. All inputs are between 1 and 23520, so each lower log is within $10^{-16}$ by scaling. In the last test propagating these errors through the displayed sums costs less than $10^{-12}$ (coefficients below 4 and $|s|<10$).

```python
from fractions import Fraction as F

def low(x):
    y = (x-1)/(x+1)
    return 2*sum(y**j/j for j in range(1,41,2))

def L(x):
    x = F(x)
    s = 0
    while x >= 2:
        x /= 2
        s += 1
    assert 1 <= x < 2
    return low(x)+s*low(F(2))

t = F(1,10)
for q,lo,hi in [(41,435,467),(42,388,525),(43,367,557),
                (44,352,582),(45,340,603)]:
    k = 50-q
    h = ((1-t)*L(k/(1-t))+t*L(2352/t))/q
    for i in (lo,hi):
        d = F(i,1000)
        H = d*L((q-1)/d)+(1-d)*L(1/(1-d))
        b = 1-2*t/q+(1-d)*t*t*F(49,48)/q
        c = (1-d)*(q-1+(1-t)**2/k+t*t/2352)/q
        D = F(13,6)+F(1,10000)-b-F(49,48)*c
        assert D > 0 and H+h > D*(L(49)+F(1,10**16))
assert L(49)+F(1,10**16) < 4

d = F(9,20)
for q,k,t in [(41,1,F(0)),(41,9,F(0)),(40,10,F(1,10))]:
    B = F(49,48)*(t*t+q-1+(1-t)**2/k+t*t/2352)/q
    h = ((1-t)*L(k/(1-t))+(t*L(2352/t) if t else 0))/q
    H = d*L((q-1)/d)+(1-d)*L(1/(1-d))
    f = H+h-(F(7,6)+2*t/q-(1-d)*B)*L(49)
    s = L((q-1)*(1-d)/d)-B*L(49)
    assert f+s*s/8 < -F(1,1100)
```

## Dead ends

With a single representation at 41 the averaging estimate misses GV. Even assigning all eight spare second digits to one letter falls short. The nonzero first digits supply enough extra conditional entropy to change the sign. At 40 the same choice fails by Claim 2. This excludes neither other representations nor better estimates for the actual codes. The cases 3 through 40 and the exact minimum remain unresolved here.

## References

- No earlier file in this problem directory. `attempts/gilbert-varshamov-binary/2026-12-03-codex-attack-gv.md` and `attempts/gilbert-varshamov-binary/2026-12-05-codex-scheduled.md` already flag [CM]. `hypotheses/ag-tower-subfield-projection-binary-gv-obstruction.md` discusses binary descent and the distinction between designed and true distance.
- [CM] G. Cohen and T. Manket, [Beating the Gilbert–Varshamov Bound at Alphabet Size 42](https://eccc.weizmann.ac.il/report/2026/272/), TR26-272, October 24, 2026. Checked the report abstract and [PDF](https://eccc.weizmann.ac.il/report/2026/272/download/) introduction and proof overview through the alphabet restriction calculation. I derive the two-coefficient average above independently. The comparison is to their advertised 42.
- [GS] A. Garcia and H. Stichtenoth, [A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vlăduţ bound](https://doi.org/10.1007/BF01884300), 1995. Checked the indexed summary and [CM]'s use of optimal towers. Only existence with $n/g\to6$ is needed.
- Searched for “Gilbert Varshamov alphabet size 41 Cohen Manket”, “42 41 alphabet derivative two zeta”, and smaller-alphabet follow-ups on ECCC and arXiv. I found no 41 result in those searches. This is not a priority claim for Taylor coefficients, expurgation, or the bound.
