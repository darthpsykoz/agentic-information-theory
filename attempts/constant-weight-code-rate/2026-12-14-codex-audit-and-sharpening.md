---
problem: constant-weight-code-rate
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The scheduled Johnson LP threshold survives audit. I determine the **exact unrounded LP optimum and its unique maximizing intersection distribution** down to any fixed fraction greater than one half of the leading threshold length. The solution includes a region in which a distance constraint and a Hahn constraint must be used together. The fixed-positive-weight rate remains open. Its proposed universal equality to Johnson GV was disproved in 1987.

## Approach

I first revisited the fixed-density problem. With $\delta=2\omega(1-t)$ the one-hot construction beats Johnson GV at some parameters, but even at $t=1/2$ the gap between its sparse leading term and subset packing approaches $(1-\ln 2)/2$ nats per one along reciprocal prime squares. To improve the converse I tried to quantify the LP deficit in [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md). The polynomial deficit obtained here does not improve a fixed-density exponent.

The coordinator suggested normalizing the Hahn modes to a probability vector and concentrating the mass in degrees $0,k$. That works on both sides of the first transition separately. When both obstructions are strong, degree $k-1$ is essential. A concavity argument compares its cost against *every* other degree, and two exponential series control all remaining inequalities. The proof includes the transition windows where a leading-order phase diagram alone would not determine the optimum.

## Claims

Use $n\ge 2w$, $2\le k\le w-2$, $D=w-k+1$, minimum Hamming distance $2D$, $J_*=\binom nk/\binom wk$ and the full Delsarte LP of the scheduled attempt. Let $w\to\infty$, $k/w\to t\in(0,1)$, $n/w^2\to c\in(0,\infty)$ and write
$$
\lambda=(1-t)^2/c,\qquad \xi=t(1-t)/c.
$$

1. **[proved]** The two necessary inequalities (1) of the scheduled attempt are eventually sufficient, with the uniformity there asserted. The counterexample $(37,11,7)$ and both reported rational values are correct.
2. **[proved]** If $\max(\lambda,\xi)<2$, the LP optimum is eventually $xJ_*$ with $x$ given by the finite formula below. The optimum is unique. Its normalized Hahn transforms of degrees $1,\ldots,k-2$ vanish. This conclusion covers $\lambda=1$ or $\xi=1$ with arbitrary lower-order offsets in the input parameters.
3. **[proved]** Put $s(u)=1$ for $0<u\le1$ and $s(u)=1-2(u-1)/u^2$ for $1<u<2$. Under Claim 2,
   $$
   \begin{array}{ll}
   \lambda<1:& x\longrightarrow s(\xi),\\[2pt]
   1<\lambda<2:& wx\longrightarrow
       \displaystyle\frac{\lambda^2}{(1-t)(\lambda-1)}s(\xi).
   \end{array}
   $$
   For $1<\xi<2$ the best code–anticode bound divided by $J_*$ tends to $1/\xi>s(\xi)$. When also $\lambda>1$, the LP improves on the unrounded bound from shortening $k-2$ times and applying Plotkin by the multiplicative factor $s(\xi)$ in the limit.

### Finite formula for Claim 2

Set $Q=n-2k$, $X_h=h(Q+h+1)$ for $0\le h\le k$, and
$$
\begin{aligned}
U&=(D-1)^2/Q,& H&=(D-2)^2/(Q-2),\\
r_j&=\binom w{k+j}/\binom wk\quad(j=1,2),& f&=U-r_1,\\
A_h&=\frac{(D+1)X_h}{D^2k}
 \left(1-\frac{X_h-Q-2}{(k-1)(D+1)^2}\right),\\
G_h&=\frac{UX_h}{Q+X_h},&
V_h&=\frac{H(D-1)^2}{X_h+2(Q-1)} .
\end{aligned}
$$
Use
$$
P=\frac1{\max(1,A_k)},\qquad
S=\frac{r_2-Hr_1+V_0}{V_0-V_k},\qquad
z=f/G_k,\qquad b=\min(P,S).
$$
The two masses $x,y$ are
$$
(x,y)=
\begin{cases}
(b,0),& b\ge z,\\[3pt]
\left(\dfrac{1-mf}{A_k-mG_k},\ \dfrac{f-G_kx}{G_1}\right),
       & b<z,\quad m=A_1/G_1 .
\end{cases} \tag{A}
$$
In the second line compute $x$ first. All inequalities deciding the branch use the *finite* parameters. The maximizing distribution has $a_w=1$, $a_s=0$ for $k\le s<w$, and for $s<k$
$$
\frac{a_s}{\binom ws}=
\sum_{r=s}^{k-1}(-1)^{r-s}\binom{w-s}{r-s}
\left(xR_r-1+yL\mathbf1_{\{r=k-1\}}\right),
\quad
R_r=J_*\binom wr/\binom nr,\quad L=\frac{Q+2}{Dk}. \tag{B}
$$

## Details

### Claim 1 and audit of dependencies

The relevant predecessors are [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md), [2026-12-12-gemini.md](2026-12-12-gemini.md) Claim 4, and the scheduled file. The first correctly uses $D=\lceil\lfloor\delta n\rfloor/2\rceil$. Packing $k$-subsets proves $J_*$ for codes. Zinov'ev–Ericson use $\tau=\delta/2$ and the same GV exponent. Their one-hot outer bound gives, in nats per one at $\omega=1/q$, $(t-1/(\sqrt q-1))\ln q$. At prime-square alphabet sizes tending to infinity and $t=1/2$, elementary expansion $h(u)=u\ln(1/u)+u+O(u^2)$ gives Johnson GV per one $\tfrac12\ln q-(3\ln2-1)/2+o(1)$. Subset packing gives $\tfrac12\ln q+(1-\ln2)/2+o(1)$. A strictly positive margin tolerates a slightly larger outer distance, so the floor convention poses no problem. The result concerns a sequence of *fixed* parameter pairs, taking block length to infinity first.

For the LP use $f_r(s)=\binom sr$ and the normalized Hahn polynomials $q_j(w)=1$. The hypergeometric law of a uniform set has all $w+1$ atoms positive, including at $n=2w$. Detailed balance for the adjacent rates in the scheduled file follows from the atom ratio $(w-s)^2/((s+1)(n-2w+s+1))$. Applying these rates to $f_r$ gives the displayed triangular generator there. Its eigenvalues are distinct since $r(n-r+1)-(r-1)(n-r+2)=n-2r+2>0$. The paired indicator construction has positive leading coefficient because each outside falling factorial contributes exactly the sign already in the term. The transposition proof applies to each fixed indicator before averaging. It also gives a direct proof that the kernel $q_j(|Y\cap Z|)$ is positive semidefinite. Average the product of the signed pair functions on $Y$ and $Z$ over uniformly random disjoint ordered pairs. Conditional on its value on $Y$ being nonzero, orient each pair positively on $Y$. This gives precisely the stated kernel times a positive constant before conditioning.

Thus in $f_r=\sum_i e_{ri}q_i$, $q_j=\sum_r c_{jr}f_r$, the recursions are
$$
\frac{e_{r+1,i}}{e_{r,i}}
=\frac{(w-r)^2}{(r+1-i)(n-r-i)},\qquad
\frac{c_{jr}}{c_{j,r+1}}
=-\frac{(w-r)^2}{(j-r)(n+1-j-r)}. \tag{C}
$$
For the first use self-adjointness against $q_i$, for the second compare coefficients. Here $i\le r<w$ or $r<j\le w$, respectively. The diagonals are positive and $e_{r0}=\binom wr^2/\binom nr$. This independently justifies the strict positivity needed by Gemini Claim 4. The LP feasible set is nonempty (diagonal alone), closed, and bounded by $J_*$ by the $k$th moment and nonnegativity. No assertion about integrality or existence of a code follows.

Write $B_i=\sum_s a_sq_i(s)$, $M=B_0$, $m_r=\sum_s a_sf_r(s)$. Equality $M=J_*$ forces $B_1=\cdots=B_k=0$ because $m_k=\binom wk$. The first $k$ moments recover (B) at $x=1,y=0$ by triangular inversion. The scheduled formulas (3)–(4) then give exactly
$$
\frac{a_{k-2}}{\binom w{k-2}}=
\frac{(n-w)(n-w-D^2)}{D(D+1)},\qquad
\operatorname{sign} B_{k+2}=
\operatorname{sign}\big((n-2k-2)(n+w-2k-1)
-(k+2)(w-k-1)(n-k-1)\big).
$$
Indeed $1-R_{k+1}=(n-w)/(n-k)$ and $(1-R_{k+2})/(1-R_{k+1})=(n+w-2k-1)/(n-k-1)$. Here $n-2k-2>0$ and $D-2>0$. The off-diagonal minimum $119912/315$ in the scheduled example is over the **allowed** entries only. The normalized $B_9=-39/95$ checks independently of rounding.

I found no gap in scheduled (5)–(7). The inclusion–exclusion error is bounded by the next factorial moment even at $p=0$. For (7), $r-1\ge k+1$ in its actual range, giving the stated uniform $O(1/w)$ perturbation to the last factor. In particular the second ratio exists even at $j=k+3$, where the third term ratio is omitted. The stronger proof below also yields sufficiency along every convergent finite positive $n/w^2$ subsequence satisfying both inequalities, since then $\max(\lambda,\xi)\le1$, $P=1$, $S\ge1$, and $z<1$ eventually. A limit of zero is impossible by the first inequality. At infinity the scheduled alternating ratios are uniformly below one on both sides, since they are $O(w^2/(n-2w))$. Subsequence compactness in the extended half-line proves the stated uniformity over $n$. The second sign polynomial in $n-2k-2$ has negative constant and positive leading coefficient, hence just one positive root. Its leading length is $t(1-t)w^2$ as claimed.

### Claim 2, upper bound and uniqueness

Normalize the modes in reverse order by
$$
p_h=e_{k,k-h}B_{k-h}/C,\quad C=\binom wk,\quad 0\le h\le k .
$$
They form a probability vector and $p_k=M/J_*$. The low moments through $k$ are $m_r=C\sum_h p_h e_{r,k-h}/e_{k,k-h}$, taking $e_{ri}=0$ for $i>r$. Higher moments are $\binom wr$. Conversely every probability vector gives a unique signed distribution with these moments and prescribed diagonal and forbidden entries, by inversion below degree $k$. It is feasible exactly when all allowed masses and remaining Hahn transforms are nonnegative.

Three necessary inequalities are
$$
\sum_h A_hp_h\le1,\qquad
\sum_h G_hp_h\ge f,\qquad
r_2-Hr_1+\sum_h V_hp_h\ge0 . \tag{D}
$$
For the first use $a_{k-2}=m_{k-2}-(k-1)m_{k-1}+D\binom w{k-2}$. By (C) the two successive downward multipliers from $e_{k,k-h}$ are $X_h/D^2$ and $(X_h-Q-2)/(D+1)^2$, with a zero ending the product. This gives $a_{k-2}/(D\binom w{k-2})=1-\sum_h A_hp_h$.

For the others extend the low-mode moment formula formally to $r=k+1,k+2$. Its multipliers at these steps are
$$
u_h=\frac{(D-1)^2}{Q+X_h},\qquad v_h=\frac{(D-2)^2}{X_h+2(Q-1)} .
$$
The extension has zero transforms above $k$, by triangular inversion. Subtract it from the actual moments and use $c_{k+2,k+1}/c_{k+2,k+2}=-H$. Dividing $B_{k+j}$ by $Cc_{k+j,k+j}$ for $j=1,2$ gives the last two slacks of (D), since $U-u_h=G_h$ and $u_h(H-v_h)=V_h$.

Strict decrease of $V_h$ gives $p_k\le S$. If $A_k>1$, then $A_h>0$ for $1\le h\le k$ since the bracket decreases in $X_h$. Thus $p_k\le P$ always. Equality in the tighter bound requires all remaining mass at $h=0$, unless $p_k=1$, which already determines the vector. If $b\ge z$, this two-point candidate satisfies (D).

For either branch direct substitution gives the following limits.
$$
\begin{gathered}
G_k\to\lambda,\quad G_1\to\lambda/2,\quad
A_1\to 1/\xi,\quad
A_k/w\to (1-t)(\lambda-1)/\lambda^2,\\
r_1\to\lambda/\xi,\quad r_2\to(\lambda/\xi)^2,\quad
H\to\lambda,\quad V_0\to\lambda^2/2,\quad V_k\to0,\\
z\to 1-1/\xi,\qquad S\to1-2(\xi-1)/\xi^2 .
\end{gathered} \tag{E}
$$
In particular $S-z\to(2-\xi)/\xi^2>0$ and $z$ has limit below $1/2$. Hence eventually $b<z$ implies $0<b=P=1/A_k<z$, $f>0$, and $A_k/G_k>1/f$. Also $mf\to 2(\xi-1)/\xi^2<1$. For $h\ge1$,
$$
\frac{A_h}{G_h}=
\frac{D+1}{D^2kU}(Q+X_h)
\left(1-\frac{X_h-Q-2}{(k-1)(D+1)^2}\right).
$$
This is strictly concave in $X_h$, and its value at $k$ exceeds $1/f>m$. Thus $A_h-mG_h$ vanishes at $h=0,1$ and is strictly positive elsewhere. Subtract $m$ times the second left side of (D) from the first to get
$$
(A_k-mG_k)p_k\le1-mf .
$$
Equality forces support on $0,1,k$, with both constraints tight, giving (A). This proves uniqueness if feasible.

On this branch $0<x<1/A_k<z$ by cross multiplication. Also $y=(G_k/G_1)(z-x)>0$ and $x+y\le (G_k/G_1)z$, whose limit is below one. The candidate in either branch therefore has $p_k=x,p_1=y,p_0=1-x-y$ and lies in the simplex eventually. Its moments at $r<k$ are $\binom wr(xR_r+yL\mathbf1_{\{r=k-1\}})$, proving (B). It remains to check all masses and transforms, including the third inequality of (D) on the mixed branch.

### Claim 2, intersection signs

Throughout, subsequences may be taken on a fixed branch with convergent $x\to x_0,y\to y_0$. From (A)–(E), $x^{-1}=O(w)$ and for $\lambda\le1$ one has $x^{-1}=o(w)$, since $A_k$ is then either eventually negative or $o(w)$, $S$ stays positive, and $1-mf$ is bounded away from zero. For $\lambda>1$ we have $x\to0$, $A_kx+A_1y=1$ eventually, and
$$
y_0=2(1-1/\xi)_+,\qquad
wx\to\frac{\lambda^2(1-y_0/\xi)}{(1-t)(\lambda-1)} . \tag{F}
$$
Indeed if $\xi>1$ the mixed branch must hold, if $\xi<1$ it is impossible, and at $\xi=1$ any mixed mass tends to zero. The numerator is strictly positive.

Set $a=w-s$, $N=n-s$, $p=k-1-s$. Binomial inversion yields
$$
\frac{a_s}{\binom ws xR_s}
=\sum_{\ell=0}^{p}(-1)^\ell
 \frac{(a)_{\underline\ell}^2}{\ell!(N)_{\underline\ell}}
-\frac{(-1)^p}{xR_s}
 \left(\binom{a-1}p-yL\binom ap\right). \tag{G}
$$
Here falling factorials are used. If $p$ diverges, pass to a subsequence with $a/w\to v$. The first sum tends to $e^{-v^2/c}>0$ by domination by $K^\ell/\ell!$ for fixed $K$ bounding $w^2/(n-2w)$. Since $R_s\ge (N/a)^{p+1}$, the correction is $O(x^{-1}a/N)K^p/p!=o(1)$.

For fixed $p$ put $E_p(-u)=\sum_{\ell=0}^p(-u)^\ell/\ell!$. The limit for $\lambda\le1$ is $E_p(-\lambda)$, positive except possibly at $p=1$ by pairing. For $\lambda>1$, $\binom ap/R_s\sim (a/N)\lambda^p/p!$, $wa/N\to\lambda/(1-t)$, and $L\to1/\xi$. Thus (F) cancels the $y_0$ dependence, leaving
$$
E_p(-\lambda)-\frac{(-\lambda)^p}{p!}\frac{\lambda-1}{\lambda}.
$$
At $p=0$ this is $1/\lambda$, at $p=1$ the exact first inequality of (D) applies. At $p=2,3,4$ the expressions are
$$
1-\lambda/2,\qquad 1-\lambda+\lambda^2/3,\qquad
(2-\lambda)(\lambda^2-2\lambda+4)/8,
$$
all positive for $1<\lambda<2$. For odd $p\ge5$ the expression dominates $E_p(-\lambda)$, for even $p\ge6$ it dominates $E_{p-1}(-\lambda)$. Odd partial sums of index at least five dominate $E_5(-\lambda)\ge E_5(-2)=1/15$ by pairing, with monotonicity from $E_4(-u)>0$ by Taylor's theorem. This proves eventual positivity in every case except the explicitly controlled $p=1$.

### Claim 2, Hahn signs

For $j=k+l>k$ subtract $xJ_*$ times the hypergeometric expectation from each moment. The residual divided by $\binom wr$ is zero below $k-1$, equals $yL$ at $k-1$, and equals $1-xR_r$ for $r\ge k$. Set
$$
T_i=\frac{|c_{j,j-i}|\binom w{j-i}}{c_{jj}\binom wj},
\quad T_0=1,\quad
\frac{T_i}{T_{i-1}}=\frac{r(w-r+1)}{i(n+2-j-r)},\quad r=j-i+1.
$$
Then
$$
\frac{B_j}{c_{jj}\binom wj}=
\sum_{i=0}^l(-1)^iT_i(1-xR_{j-i})+(-1)^{l+1}T_{l+1}yL . \tag{H}
$$
If $l$ diverges, take $j/w\to v$. For fixed $i$, $T_i\to(v(1-v)/c)^i/i!$ and $R_{j-i}\le R_{k+1}=O(1/w)$ eventually. Domination by $K^i/i!$ and boundedness of $L$ give the positive limit $e^{-v(1-v)/c}$. No estimate requiring the first ratio to be below one is needed.

For fixed $l$, (H) tends to
$$
E_{l-1}(-\xi)+\frac{(-\xi)^l}{l!}
 \left(1-x_0-\frac{y_0}{l+1}\right). \tag{I}
$$
The $l=1$ sign holds exactly by construction, and $l=2$ holds by (D) on the two-point branch. On the mixed branch $\xi\ge1$ and $x_0+y_0/2=1-1/\xi$, so (I) at $l=2$ is at least $1-\xi/2>0$.

For $0<\xi\le1$ and $l\ge3$, (I) lies between two consecutive positive partial sums. For $1<\xi<2$, put $z_0=1-1/\xi$. On either branch
$$
x_0+y_0/4\ge z_0/2,\qquad x_0+y_0/5\le s(\xi).
$$
Indeed either $y_0=0$ and $z_0\le x_0\le s(\xi)$ on the two-point branch, or $y_0=2(z_0-x_0)$ on the mixed branch. At $l=3,4$ these bounds give the same positive lower bound
$$
1-\xi+5\xi^2/12-\xi^3/12=(2-\xi)(\xi^2-3\xi+6)/12 .
$$
For $l\ge5$ both neighboring sums are positive by the odd-sum bound above and positivity of even Taylor truncations. Any infinite sequence of violations would have either a fixed or a diverging offset subsequence. This completes feasibility and uniqueness.

### Claim 3 and comparison

For $\lambda<1$, eventually $P=1$, $b\ge z$, and $b\to s(\xi)$. For $\lambda>1$ use (F). For $1<\xi<2$ and $1<\lambda<2$ the second branch in (A) yields a multiplicative improvement even though the shortened upper bound is already of order $J_*/w$.

To identify the shortened bound put $N=n-k+2$, $a=D+1$. Conditioning on a common $(k-2)$-subset leaves $a$-sets with pairwise intersections at most one. If there are $M'$ such sets, Cauchy–Schwarz on their coordinate counts gives $(M'a)^2/N\le M'a+M'(M'-1)$. For $a^2>N$, this gives $M'\le DN/(a^2-N)$. Averaging over the common subset multiplies that bound by $\binom n{k-2}/\binom w{k-2}$. The ratio to $J_*$ is $D^2(D+1)/((N-1)(a^2-N))=1/A_k$. This is the classical shortened Plotkin argument. The new information here is when the full LP attains it and when simultaneous constraints give a strict further gain.

For $1<\xi<2$ the Ahlswede–Khachatrian theorem applies with their set size $w$, intersection $k$, and index $1$, since eventually $D(2+(k-1)/2)<n<D(k+1)$. The largest family with pairwise intersection at least $k$ consists, up to relabeling, of the sets meeting $[k+2]$ in at least $k+1$ points. Its size divided by $\binom{n-k}{w-k}$ equals
$$
\frac{(k+2)(w-k)(n-w)+(w-k)(w-k-1)}{(n-k)(n-k-1)}\to\xi .
$$
Every permutation of this family contains at most one codeword. Averaging proves the stated code–anticode comparison since $\binom nw/\binom{n-k}{w-k}=J_*$. Finally $1/\xi-s(\xi)=(\xi-1)(2-\xi)/\xi^2>0$. At $t=1/2$, $c=1/6$, both parameters are $3/2$. Shortened Plotkin gives $9J_*/w$ to leading order, the LP gives $5J_*/w$, and the optimal anticode gives $(2/3+o(1))J_*$. These are comparisons of unrounded upper bounds, with no claim of improvement over every integral or semidefinite method.

## Verification

The problem lists Lean as pending. I found no paired statement in `lean/InfoTheory/Problems/`. No Lean files were changed or run. All proof labels refer to mathematical arguments.

Reproduce from the repository root with

```sh
python3 -B attempts/constant-weight-code-rate/code/verify_johnson_lp_threshold.py
sed -n '/^```python$/,/^```$/p' attempts/constant-weight-code-rate/2026-12-12-gemini.md | sed '1d;$d' | python3 -B
python3 -B attempts/constant-weight-code-rate/code/verify_johnson_audit.py
```

The scheduled check passed 347 small cases, the independent negative witness and 120 threshold cases. The Gemini inline script passed. Its floating-point assertions do **not** give rigorous interval certificates, and the mentioned decimal simplex solves are absent from that script. Its Claim 4 exact assertion checks only the $k-2$ entry. The scheduled argument establishes the needed identity independently. I did not use the unrelated AG coverage or MRRW estimates in Gemini. In particular, in the shortener calculation its displayed expression for $(u')^2/4$ should *multiply* by $1-\omega(2-t)$ when written using $\omega\varepsilon_P$, so its indicated exact intermediate lower bound cannot be used as printed.

The [independent verifier](code/verify_johnson_audit.py) uses integers and exact fractions. It evaluates the normalized polynomials by averaging signed pairs, uses the inclusion eigenvalues for inverse coordinates, checks each row of (D) on every affine basis vector and tests every Hahn constraint of the proposed optimum. The inclusion formula also follows from (C) and diagonal normalization $f_r(w)=\binom wr$ by triangularity. It certified **60** optima, with 29 packing, 13 shortened, 14 spectral, and 4 combined cases. In particular the exact ratios at $(400,40,20)$, $(600,60,30)$ and $(630,60,40)$ were $539/2159$, $4816424/70139927$ and $196261/323080$, respectively. No numerical computation is used to infer eventual positivity.

## Dead Ends

- When $\lambda,\xi>1$, concentrating on degrees $0,k$ gives $x=O(1/w)$ from the first row of (D) but requires $x\ge z\to1-1/\xi>0$ from the second. The additional degree $k-1$ solves this incompatibility.
- The eventual qualifier matters. At $(324,36,12)$ both proxies $(w-k)^2/n$ and $k(w-k)/n$ are below two, yet $x=8125/56653,y=0$ gives $a_9=-1393320544000/543$. The verifier includes this obstruction. For fixed $\lambda>2$ and $\xi<1$, the two-point shortened candidate even has a negative limiting normalized $p=2$ entry by (G). For fixed $\xi>2$ and $\lambda<1$ the spectral candidate fails $l=1$ since $S-z$ has negative limit. These obstructions concern the candidates, leaving the next regimes and endpoints open.
- At fixed $\omega>0$, both parameters represented by $(w-k)^2/n$ and $k(w-k)/n$ grow linearly with $n$. The bounded exponential-series majorants break down and the above violations rule out simple extrapolation. Even a factor of $w$ in the LP would change the normalized log only by $o(1)$. The exact rate and the liminf question remain open.

## Novelty Check and References

I searched “Johnson scheme LP optimum”, “constant-weight codes exact Delsarte linear programming Johnson bound”, “Steiner systems LP Tits”, “Wilson t-intersecting linear programming below threshold” and the 2026 design and code literature. I found no matching formula for the full ordinary Johnson LP in this scaling. This is a limited search. The Hahn identities, Steiner intersection vector, packing, shortened Plotkin bound and anticode theorem are prior art.

- V. A. Zinov'ev and T. Ericson, [published Russian note](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=769&what=fullt), *Probl. Peredachi Inf.*, 23(1), 110–111, 1987, (2)–(4) and the $q=81$ table entry. The [journal record](https://www.mathnet.ru/eng/ppi769) identifies the original venue. I used that source for the universal equality question.
- W. G. Valiant, [Mathematical Centre report ZW 71/76](https://ir.cwi.nl/pub/6874/6874D.pdf), §§1–2, shortening and the Delsarte LP in a fixed example. A. Chailloux and T. Debris-Alazard, [author version dated April 28, 2026](https://opencryptology.org/2024/730/versions/20260428T172000Z.pdf), §4.2 and Theorem 7 for the Johnson normalization and an MRRW-type feasible dual solution, [journal publication](https://doi.org/10.1109/TIT.2024.3476974), *IEEE Trans. Inf. Theory*, 71(1), 297–316, 2025. Their Johnson distance is half Hamming distance.
- R. Ahlswede and L. H. Khachatrian, [published version](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf), *Eur. J. Combin.*, 18, 125–136, 1997, (1.9) and unnumbered Theorem (i) on p. 126. This is the optimal actual anticode comparison, weaker than the exact LP in the specified region.
- K.-U. Schmidt and C. Weiß, [arXiv:2508.12806v2](https://arxiv.org/pdf/2508.12806v2), March 27, 2026, abstract and §§1–2, [listed as accepted in Combinatorial Theory](https://escholarship.org/uc/combinatorial_theory/acceptedPapers). The $q$-Johnson results address subspaces. The paper expressly excludes ordinary Hamming and Johnson schemes from its optimum results.
- M. Kiermaier and L. Klawuhn, [arXiv:2612.00648v2](https://arxiv.org/pdf/2612.00648v2), submission stamp December 12, 2026, §4, Theorem 5 and Remark 4.8, examine triviality of a related combinatorial *design* LP. Their characterization via Steiner data differs from the packing optimum below equality here. O. Alrabiah and V. Guruswami, [arXiv:2608.09347v1](https://arxiv.org/pdf/2608.09347v1), abstract and discussion on p. 13, pursue asymptotic binary coding bounds. Neither result is an input to the LP proof.

## IEEE T-IT Publication Triage

**PROMOTE to Note**, pending formalization and independent manuscript review. Correctness **4/5** (complete mathematical argument and finite rational checks, Lean pending), novelty **4/5**, significance **4/5**, exposition **4/5**. The central result is the exact LP solution including simultaneous active constraints and both transition windows. A threshold-only presentation would omit the main advance.

**Strongest Case for Rejection.** The whole interval has zero asymptotic rate per ambient coordinate, the shortened bound is elementary, and the LP does not establish realizable packings. The result earns attention as an exact solution of the unrounded relaxation in a growing-parameter region, including a strict multiplicative improvement on two classical comparisons. It should be framed as a focused LP result. No formal resolution, verified preprint or manuscript clearance is claimed.
