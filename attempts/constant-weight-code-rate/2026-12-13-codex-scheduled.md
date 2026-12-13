---
problem: constant-weight-code-rate
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The universal Johnson–Gilbert–Varshamov equality in the problem is already false by Zinov'ev and Ericson (1987). The exact rate at fixed relative weight and distance remains open. In a sparse finite-length regime, this attempt determines exactly when the full Delsarte linear program attains the Johnson packing bound, uniformly in the length once the weight is large and the distance is proportional to the weight.

## Approach

Write $2D$ for the required Hamming distance and $k=w-D+1$ for the size of a subset that can occur in at most one codeword. The prior attempt identified the unique candidate distribution for Johnson equality. I studied its full Hahn transform in the binomial basis and its intersection entries by truncated inclusion–exclusion. Each of these gives one necessary inequality, and together they suffice in the stated regime.

## Claims

For $n\ge 2w$, let $J_*=\binom nk/\binom wk$ and let $A_{\rm LP}$ denote the unrounded Delsarte LP optimum in $J(n,w)$ at minimum Hamming distance $2D$.

1. **[proved]** If $2\le k\le w-2$ and $A_{\rm LP}=J_*$, then
   $$
   \begin{split}
   n-w&\ge D^2,\\
   (n-2k-2)(n+w-2k-1)&\ge (k+2)(w-k-1)(n-k-1).
   \end{split}
   \tag{1}
   $$
   The first condition is from the prior attempt. The second can fail even with all the candidate intersection entries strictly positive. For $(n,w,k)=(37,11,7)$, the smallest off-diagonal entry is $119912/315$, while the degree-nine Hahn transform divided by its multiplicity is $-39/95$.
2. **[proved]** For any sequence $k=k(w)$ with $k/w\to t\in(0,1)$, for all sufficiently large $w$ and **every** integer $n\ge2w$, equality $A_{\rm LP}=J_*$ holds if and only if both conditions in (1) hold. In particular, the first length at which equality holds, divided by $w^2$, tends to
   $$
   \max\{(1-t)^2,\ t(1-t)\}.
   $$
   For example, at $t=2/3$ the threshold is $(2/9+o(1))w^2$, twice the leading length required by the first condition alone.

## Details

### Johnson equality and the binomial basis

Use the intersection coordinate $x$ between a fixed $w$-set and a uniformly sampled $w$-set, and write $f_r(x)=\binom xr$. Let $q_j(x)$ be the normalized degree-$j$ Hahn polynomial for this hypergeometric law, with $q_j(w)=1$. These are the Johnson LP polynomials divided by their positive multiplicities, in the intersection convention. The linear program maximizes $\sum_x a_x$ subject to $a_w=1$, $a_x=0$ for $k\le x<w$, $a_x\ge0$, and $B_j=\sum_x a_xq_j(x)\ge0$ for $1\le j\le w$.

The Johnson graph generator acts on functions of $x$ by the upward and downward rates $(w-x)^2$ and $x(n-2w+x)$, respectively. It is self-adjoint for the hypergeometric law. The two binomial difference identities and multiplication by $x$ give, for $r\ge1$,
$$
\mathcal L f_r=-r(n-r+1) f_r+(w-r+1)^2 f_{r-1}.
$$
Thus $\mathcal L q_j=-j(n-j+1)q_j$ by orthogonality to the polynomials of lower degree. The leading coefficient of $q_j$ is positive. To see the sign, fix the reference $w$-set and average the products $\prod_{i=1}^j(\boldsymbol1_{u_i\in Y}-\boldsymbol1_{v_i\in Y})$ over ordered samples of distinct $u_i$ inside and distinct $v_i$ outside that set. Each product is orthogonal, as a function of the uniform $w$-set $Y$, to every subset indicator of degree less than $j$. Swapping the elements of a pair absent from that indicator reverses the sign and preserves the uniform law. On expanding the products, the averaged term with $i$ inside elements is proportional to $(-1)^{j-i}(x)_{\underline i}(w-x)_{\underline{j-i}}$, with a positive proportionality constant. Each such term has positive leading coefficient. Their sum has value one at $x=w$, identifying it with $q_j$.

Write $q_j=\sum_{r=0}^j c_{jr}f_r$. Comparing coefficients in the generator identity gives $c_{jj}>0$ and
$$
\frac{c_{j,r}}{c_{j,r+1}}
=-\frac{(w-r)^2}{(j-r)(n+1-j-r)},\qquad 0\le r<j.
\tag{2}
$$
For completeness, $f_k$ has strictly positive coefficients in the $q_j$ basis for $0\le j\le k$. At $k=j$ the coefficient is positive by leading terms. For $r>j$, self-adjointness gives
$$
[r(n-r+1)-j(n-j+1)]\langle f_r,q_j\rangle
=(w-r+1)^2\langle f_{r-1},q_j\rangle.
$$
The bracket is positive for $j<r\le w\le n/2$, which proves positivity by induction. The constant coefficient of $f_r$ is its mean $\binom wr^2/\binom nr$, by counting the $r$-subsets of the fixed set.

For a feasible LP vector, $\sum_x a_xf_k(x)=\binom wk$, so positivity gives $A_{\rm LP}\le J_*$. The feasible set is closed and bounded by this objective bound and nonnegativity, hence the optimum is attained. Equality forces $B_1=\cdots=B_k=0$ and $B_0=J_*$. These requirements mean that the moments through degree $k$ equal $J_*$ times the hypergeometric moments. With $a_w=1$, binomial inversion gives the unique candidate
$$
\frac{a_s}{\binom ws}
=\sum_{\ell=0}^{k-1-s}(-1)^\ell\binom{w-s}{\ell}(R_{s+\ell}-1),\qquad
R_r=\frac{\binom{n-r}{k-r}}{\binom{w-r}{k-r}},\qquad 0\le s<k .
\tag{3}
$$
Indeed, the moment at order $r<k$, after subtracting the diagonal term, is $\binom wr(R_r-1)$. The equation at order $k$ holds by the definition of $J_*$. This proves the equality criterion used in Claim 4(a) of the previous attempt.

### The two necessary inequalities

With $s=k-2$, the right side of (3) is
$$
(R_{k-2}-1)-(w-k+2)(R_{k-1}-1)
=\frac{(n-w)(n-w-D^2)}{D(D+1)}.
$$
This is the previous necessary condition. Subtracting the hypergeometric moments scaled by $J_*$ leaves zero moments through order $k$ and moments
$$
d_r=\binom wr(1-\eta_r),\qquad \eta_r=J_*\frac{\binom wr}{\binom nr},\qquad k<r\le w.
\tag{4}
$$
All $d_r$ are positive since $\eta_k=1$ and $\eta_{r+1}/\eta_r=(w-r)/(n-r)<1$. For $j>k$, orthogonality of $q_j$ to the constant gives $B_j=\sum_{r=k+1}^j c_{jr}d_r$. In particular, $B_{k+1}>0$. By (2), the sign of $B_{k+2}$ is the sign of
$$
d_{k+2}-\frac{(w-k-1)^2}{n-2k-2}d_{k+1}.
$$
The ratio $d_{k+2}/d_{k+1}$ equals
$$
\frac{w-k-1}{k+2}\frac{n+w-2k-1}{n-k-1}.
$$
This yields the second inequality in (1), with positive denominators under the hypotheses. The exact witness values in Claim 1 follow from (3) and the independent spectral formula in the verification script.

### Sufficiency of the two inequalities for growing weight

It is enough to consider any sequence of lengths for which both inequalities hold and prove eventual feasibility. If infinitely many such lengths fail, pass to a subsequence along which $n/w^2\to C\in[0,\infty]$. The first inequality excludes $C=0$. If $C<\infty$, taking limits in (1) gives
$$
C\ge\max\{(1-t)^2,\ t(1-t)\}.
\tag{5}
$$

**Intersection entries.** In (3) put $a=w-s,\ N=n-s,\ p=k-1-s$. The ratio $R_{s+\ell}/R_s=(a)_{\underline\ell}/(N)_{\underline\ell}$ converts (3) to
$$
\frac{a_s}{\binom ws R_s}
=\sum_{\ell=0}^p(-1)^\ell\mathbb E\binom{X}{\ell}
-\frac{(-1)^p\binom{a-1}{p}}{R_s},
\tag{6}
$$
where $X$ is the intersection size of two independent uniform $a$-sets in an $N$-set. The final term uses the partial alternating binomial sum. Since $R_s=(N)_{\underline{p+1}}/(a)_{\underline{p+1}}\ge (N/a)^{p+1}$, its magnitude is at most $(a/N)(a^2/N)^p/p!$.

For $0<C<\infty$, choose a fixed $M>0$ that bounds $a^2/(N-a)$ for all $s$ and all sufficiently large $w$. The probability of $X=0$ is $\prod_{h=0}^{a-1}(1-a/(N-h))$, bounded below by $e^{-2M}$ using $\ln(1-u)\ge-2u$ for $0\le u\le1/2$. By the two consecutive inclusion–exclusion truncations, the error of the first sum in (6) relative to this probability is at most $\mathbb E\binom{X}{p+1}\le M^{p+1}/(p+1)!$. The final term in (6) tends to zero uniformly in $s$, since $a/N=O(1/w)$ and $M^p/p!\le e^M$. Hence all entries with $p$ above a fixed sufficiently large cutoff are positive. For bounded $p$, $a/w\to1-t$ and each moment in (6) tends to $\lambda^\ell/\ell!$ with $\lambda=(1-t)^2/C\le1$. For $p=0$ and for each $p\ge2$, the limiting partial sum is positive. For $p\ge2$, pair terms of opposite signs beginning with the constant term. The first pair is nonnegative and the next positive term either stands alone or dominates its partner when $\lambda>0$. At $\lambda=0$ the sum is one. The only remaining case $p=1$ is precisely the first inequality in (1).

For $C=\infty$, consecutive magnitudes in (3) have ratio at most $w^2/(n-w)$. In fact $R_{r+1}-1\le (w-r)(R_r-1)/(n-r)$ for $r<k-1$. The ratios are eventually less than one, so every entry is positive by pairing the alternating terms.

**Hahn transforms.** For $j\ge k+3$, write $B_j=T_0-T_1+\cdots+(-1)^{j-k-1}T_{j-k-1}$, with $T_\ell=|c_{j,j-\ell}|d_{j-\ell}>0$. For $\ell\ge1$ in this range put $r=j-\ell+1$. By (2) and (4),
$$
u_\ell=\frac{T_\ell}{T_{\ell-1}}
=\frac{r(w-r+1)}{\ell(n+2-j-r)}
  \frac{1-\eta_{r-1}}{1-\eta_r}.
\tag{7}
$$
The last factor is at most one. When $C=\infty$, the ratios are uniformly less than one for large $w$. When $C<\infty$, the upper limit of $\max_{k+2\le r\le w} r(w-r+1)/w^2$ is $1/4$ if $t\le1/2$, and $t(1-t)$ if $t>1/2$. Both are at most $C$ by (5). It follows that $u_\ell\le(1+o(1))/\ell$ uniformly in $j,\ell$. Also $0\le\eta_{r-1}\le\eta_{k+1}=O(1/w)$. Formula (7) gives $u_2=u_1/2+O(1/w)$ uniformly in $j$, since shifting $r$ by one changes the numerator before division by $O(w)$, and the denominator before the factor $\ell$ is of order $w^2$.

If $u_1<1$, the first pair is positive and all subsequent pairs are nonnegative. If $u_1\ge1$, then $u_1=1+o(1)$, $u_2=1/2+o(1)$, and $u_3\le 1/3+o(1)$ when present. Use $u_3=0$ if there is no $T_3$. Grouping the remaining terms in nonnegative pairs gives
$$
B_j/T_0\ge 1-u_1+(1-u_3)u_1u_2>0
$$
for large $w$, uniformly in $j$. Thus all degrees above $k+2$ pass. The degree $k+2$ passes by the second inequality in (1), and the lower degrees were already verified. The candidate distribution is feasible, contradicting any infinite subsequence of failures.

Finally, for all sufficiently large $w$, the first condition in (1) is a length threshold and so is the second. In the latter, set $z=n-2k-2\ge0$. Its left side minus its right side is a monic quadratic in $z$ with negative constant term, so it changes sign once on $z\ge0$. The positive root divided by $w^2$ tends to $t(1-t)$, by the quadratic formula. The first length threshold divided by $w^2$ tends to $(1-t)^2$.

## Verification

From the repository root run:

```sh
python3 attempts/constant-weight-code-rate/code/verify_johnson_lp_threshold.py
```

The script uses exact rational arithmetic. It checks the binomial moments, compares the Hahn recurrence evaluation to the Eberlein eigenvalue formula, checks the two signs in (1), and evaluates all feasibility conditions at lengths around the two thresholds. The finite checks supplement the proof. The catalog has no frozen Lean statement for this problem, and these claims have no Lean formalization.

## Dead ends

The published one-hot Goppa construction settles the proposed universal equality but supplies no matching upper bound for the exact rate. On the converse side, the Johnson equality vector fails the LP constraints below the threshold, which gives strict improvement over the unrounded Johnson value. A quantitative estimate of the LP gap remains open. In the catalog's fixed-$\omega$ asymptotic $n/w^2\to0$, the first condition already fails. Determining the corresponding rate exponent or its sparse constant correction requires controlling the optimum away from the Johnson equality vector.

## References

- Prior attempts read in full: [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md) and [2026-12-12-gemini.md](2026-12-12-gemini.md). Claim 4 of the latter supplies the equality candidate and the first obstruction.
- V. A. Zinov'ev and T. Ericson, published Russian note (1987), equations (2)–(4) and the $q=81$ row. Their half-distance parameter $\tau$ is $\delta/2$ here. The one-hot Goppa construction gives a strict improvement over the same Johnson GV exponent. [Published note](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=769&what=fullt)
- A. Chailloux and T. Debris-Alazard, *New Solutions to Delsarte's Dual Linear Programs*, April 2026 version, §4.2 for the Johnson LP polynomials and normalization. W. G. Valiant's 1976 prepublication gives the Eberlein expression in §2 and distinguishes LP tightness from code existence in a fixed example. [Current author version](https://opencryptology.org/2024/730/versions/20260428T172000Z.pdf) · [Valiant prepublication](https://ir.cwi.nl/pub/6874/6874D.pdf)
- I searched for “Delsarte LP Johnson bound tight Steiner system,” “Steiner systems quadratic block size Delsarte Johnson LP,” and “Steiner system generalized Fisher inequality dual Hahn.” I also checked Liu and Shangguan's fixed-parameter packing regime and Alrabiah and Guruswami's rate bounds. I did not find the two inequalities as an eventual sufficient test, or the resulting threshold for $k/w\to t$. The contribution here concerns the full unrounded LP and makes no priority claim about the standard moment and Hahn identities. [Liu–Shangguan](https://www.sciencedirect.com/science/article/pii/S0097316524000943) · [Alrabiah–Guruswami](https://arxiv.org/abs/2608.09347)
