---
problem: poisson-channel-discrete-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt reduces the frozen sublinearity question to a lower bound on how deep the
exact KKT gap can be. Write $\Lambda_A$ for the depth of the worst unit window of the
gap in square-root coordinates. I prove $N(\lambda_0,A)\le(\tfrac e2+o(1))\sqrt{A\,\Lambda'_A}+O_{\lambda_0}(\Lambda'_A+\log A)$,
where $\Lambda'_A=\Lambda_A+O_{\lambda_0}(\log A)$. So $\Lambda_A=O(A^{1-2\delta})$ implies
the frozen `Statement` with exponent $\delta$. In particular $\Lambda_A=O(A^{1/3})$ would
give $N=O(A^{2/3})$. That matches the claimed lower bound $\Omega(A^{2/3})$ of
`2026-12-06-gemini-4-neon-a23-support-lower-bound.md`. If that claim is right, then
$\Lambda_A\gtrsim A^{1/3}$, so this route can reach the conjectured order and no better.

The proof is self-contained. Its key point is an exact identity: in the root coordinate
$\zeta=2\sqrt u$, a Poisson row grows like $e^{(\operatorname{Im}\zeta)^2/2}$, exactly as a
Gaussian row does. I also computed $\Lambda_A$ on the stored exact optimizers ($A\le424$).
It grows like $1.7\,S^{2/3}$, where $S$ is the square-root width, but the range is too short
to tell this apart from other laws. On the same optimizers, Jensen's inequality is nearly an
equality in interior windows: the real double zeros at atoms account for almost the whole
Jensen budget.

## Approach

All earlier zero-counting upper bounds put the anchor at an endpoint: at $G(0)=1$
(Barletta–Dytso–Shamai, `2026-12-03-codex-attack-poisson.md`) or at $x=-1$ beyond the
peak (`2026-12-08-codex-scheduled.md`). With the anchor at an endpoint, a disk that reaches
the interior has complex growth of order $B$, so the bound is linear. The Dead Ends of
`2026-12-08-codex-scheduled.md` already say that interior anchors need "a lower magnitude
estimate on the exact gap there", and `2026-12-04-codex-scheduled.md` (Claim 5) shows that
feasibility alone does not give one. Here that missing input is made quantitative.

The method has three steps:

1. Extend the gap $F(u)=D(p_u\|P_Y)-C$ analytically and bound it in the root coordinate.
   The bound is Gaussian, with no loss in the exponent.
2. Count zeros by Jensen's formula in windows of root length about $\sqrt{\Lambda}$, each
   centred at the best interior point.
3. Optimize the window size.

The resulting trade-off, support size against gap depth, is two-sided at the conjectured
order.

## Claims

Notation. Fix $\lambda_0\ge0$ and $A\ge1$. Put $B=A+\lambda_0$, let $u=x+\lambda_0\in[\lambda_0,B]$ be the
intensity, and let $P^*$ be the unique optimal law of $u$. Let $P=P_Y$ be its output, $C$ the
capacity in nats, and $p_u(y)=e^{-u}u^y/y!$. Root coordinates are $\zeta=2\sqrt u$, with
$r_{lo}=2\sqrt{\lambda_0}$ and $L=2\sqrt B$. Set $M_y=y!P(y)=\mathbb E[e^{-U}U^y]$ and
$\ell_y=\log M_y$. Define
$$F(u)=u\operatorname{Log}u-u-\sum_{y\ge0}p_u(y)\ell_y-C,\qquad f(\zeta)=F(\zeta^2/4).$$
For real $u>0$, $F(u)=D(p_u\|P)-C\le0$ on $[\lambda_0,B]$, with equality on the support.
The **gap depth** is
$$\Lambda_A:=\max_{s\in[r_{lo}+\frac12,\,L-\frac12]}\ \min_{|t-s|\le 1/2}\ \log\frac1{|f(t)|}\qquad(\text{root coordinates}).$$
It measures the worst unit window by that window's best point.

1. **[proved]** (A priori output bounds.) There is a constant $K_{\lambda_0}$ such that, for all
   $A\ge1$ and all integers $y\ge0$,
   $0\le\log\frac1{P(y)}\le K_{\lambda_0}(1+B)^{3/2}\,\big(1+(y-B)_+\,(1+\log(1+y))\big)$.
   Consequently $\sum_y p_t(y)\,|\ell_y|\le K_{\lambda_0}(1+B)^3$ for $0\le t\le4B$.
2. **[proved]** (Gaussian growth in root coordinates.) $f$ is analytic on $\operatorname{Re}\zeta>0$,
   and for $\operatorname{Re}\zeta>0$, $|\zeta|\le4\sqrt B$,
   $$|f(\zeta)|\le K_{\lambda_0}(1+B)^4\,e^{(\operatorname{Im}\zeta)^2/2}.$$
   The exponent is exact: $|u|-\operatorname{Re}u=(\operatorname{Im}\zeta)^2/2$ for $u=\zeta^2/4$.
3. **[proved]** (Local Jensen count.) Let $0<r<R<\zeta_0$ be real, with $\zeta_0+R\le4\sqrt B$
   and $f(\zeta_0)\ne0$. Then the number $n$ of atoms of $P^*$ whose root coordinate lies in
   $(\zeta_0-r,\zeta_0+r)$ satisfies
   $$(2n-2)\log\frac Rr\ \le\ \frac{R^2}4+\log\big(K_{\lambda_0}(1+B)^4\big)+\log\frac1{|f(\zeta_0)|}.$$
4. **[proved]** (Gap-depth reduction.) Put $\Lambda'_A:=\max\{2,\ \Lambda_A+\log(K_{\lambda_0}(1+B)^4)\}$ and
   assume $\Lambda'_A\le B/4$. Then
   $$N(\lambda_0,A)\ \le\ (\Lambda'_A+1)\Big(\frac{L}{\,4\sqrt{\Lambda'_A}/e-1\,}+1\Big)+e\,(2\Lambda'_A+2)+O_{\lambda_0}(\log B)
   =\Big(\frac e2+O(\Lambda_A'^{-1/2})\Big)\sqrt{B\,\Lambda'_A}+O_{\lambda_0}(\Lambda'_A+\log B).$$
5. **[proved]** (Corollary.) Suppose that for some fixed $\lambda_0$, $\delta\in(0,\tfrac12)$ and $K$,
   $\Lambda_A\le KA^{1-2\delta}$ for all large $A$. Then $N(\lambda_0,A)=O(A^{1-\delta}+\sqrt{A\log A})$. So the
   conclusion of the frozen `Statement` holds at that $\lambda_0$ with exponent $\min(\delta,\tfrac12-\epsilon)$.
   Small $A$ are absorbed into $K$ because $N$ is finite and bounded on compacts by
   Barletta–Dytso–Shamai. In particular, $\Lambda_A=O(A^{1/3})$ implies $N=O(A^{2/3})$.
6. **[sketch]** (Conditional sharpness.) Assume Claim 3 of
   `2026-12-06-gemini-4-neon-a23-support-lower-bound.md` holds: on $[B/4,3B/4]$ the optimal
   output is within $e^{-cB^{1/3}}$ (in $\ell^2$) of the modified digamma reference. Then
   $\Lambda_A\ge c'B^{1/3}-O(\log B)$. Hence Claim 4 can prove no more than $O(A^{2/3})$. If, in
   addition, $\Lambda_A=O(A^{1/3})$, then $N=\Theta(A^{2/3})$. Unconditionally, Claim 4 combined with
   any lower bound $N\ge g(A)$ gives $\Lambda'_A\ge(4/e^2-o(1))\,g(A)^2/A$. For example,
   $g=\sqrt{A\ln A}/(\sqrt2\pi)$ (`2026-12-02-codex-quantitative-support.md`, unreviewed) gives
   $\Lambda'_A\gtrsim\ln A$.
7. **[heuristic]** (Measured gap depth, float64.) On the 179 ($\lambda_0=0$) and 205 ($\lambda_0=1$) stored exact
   optimizers of `2026-12-06-claude-opus-5-5-awgn-correspondence.md`, $\Lambda_A$ grows from 1.4 to
   19.8. The deepest window always lies near the middle of the root interval. Over $S\ge12$, where
   $S=2(\sqrt B-\sqrt{\lambda_0})$, the log-log slope of $\Lambda_A$ against $S$ is 0.71 ($\lambda_0=0$) and 0.67
   ($\lambda_0=1$). The fit $\Lambda\approx1.70\,S^{2/3}+0.02$ at $\lambda_0=1$ has essentially no intercept,
   which is what $\Lambda_A\asymp B^{1/3}$ predicts. However, $\log S$, $S^{1/2}$ and linear models fit with
   nearly the same rms (0.94–1.07, set by the sawtooth at atom births). So these data do not
   discriminate between the laws. The ratio $N/(S\sqrt{\Lambda_A})$ falls from 0.6 to about 0.135 and
   is nearly flat over $133\le A\le424$.
8. **[heuristic]** (Jensen is nearly tight.) At $A=424.3$ ($\lambda_0=0$) and $A=411.5$ ($\lambda_0=1$) I took
   interior centres at $0.3L$, $0.5L$ and $0.7L$ and radii $R=4,6,8$. In 15 of the 18 disks, the
   numerical Jensen budget $\frac1{2\pi}\oint\log|f|-\log|f(\zeta_0)|$ equals the contribution
   $2\sum\log(R/|a-\zeta_0|)$ of the real double zeros at atoms to within 0.4. In the other three
   (the $0.5L$ disks at $\lambda_0=1$) about 2.1–3.5 is left over. In most of these disks, then, the
   atoms are essentially the only zeros. Also, $\max_\theta[\log|f|-(\operatorname{Im}\zeta)^2/2]\le-2.7$
   on every circle, so in practice the $\log(K(1+B)^4)$ term in Claim 2 is not needed. The
   reduction loses only through Jensen's own disk geometry and the depth $\Lambda_A$.

## Details

### Claim 1

*Interior counts.* Let $y$ be an integer with $\lambda_0\le y\le B$. Apply the KKT inequality at
the feasible intensity $v=y$: $D(p_y\|P)\le C$. Split off the term $z=y$ and apply the log-sum
inequality to the rest:
$$\sum_{z\ne y}p_y(z)\log\frac{p_y(z)}{P(z)}\ge(1-p_y(y))\log\frac{1-p_y(y)}{1-P(y)}\ge-\frac1e.$$
Hence $p_y(y)\log\frac{p_y(y)}{P(y)}\le C+\frac1e$, that is,
$\log\frac1{P(y)}\le\frac{C+1/e}{p_y(y)}+\log\frac1{p_y(y)}$. Since $y!\le e\,y^{y+1/2}e^{-y}$, we have
$p_y(y)\ge1/(e\sqrt y)$ for $y\ge1$, and $p_0(0)=1$. Duality with the output $\mathrm{Pois}(B)$
gives $C\le\max_{u\in[\lambda_0,B]}D(p_u\|p_B)\le B$. So $\log\frac1{P(y)}\le E_0:=e\sqrt{B}(B+1)+1+\log B$
on these counts.

*Counts below $\lambda_0$.* The same argument at $v=\lambda_0$ bounds the finitely many $y<\lambda_0$ by
$K_{\lambda_0}(B+1)$.

*Counts above $B$.* Here I use log-convexity. By Cauchy–Schwarz, $M_y^2\le M_{y-1}M_{y+1}$, so
$\varphi(y)=\log M_y$ is convex. Let $y_0=\lfloor B\rfloor$, which satisfies $y_0>\lambda_0$ and
$y_0\ge1$ because $A\ge1$. Also $\varphi(0)=\log\mathbb E e^{-U}\le0$. For $y>y_0$, convexity gives
$\frac{\varphi(y)-\varphi(y_0)}{y-y_0}\ge\frac{\varphi(y_0)-\varphi(0)}{y_0}\ge\frac{\log y_0!-E_0}{y_0}\ge\log y_0-1-\frac{E_0}{y_0}$.
Therefore
$$\log\tfrac1{P(y)}=\log y!-\varphi(y)\le\log\tfrac{y!}{y_0!}+E_0-(y-y_0)\big(\log y_0-1-\tfrac{E_0}{y_0}\big)\le E_0+(y-y_0)\big(\log\tfrac y{y_0}+1+\tfrac{E_0}{y_0}\big).$$
Here $E_0/y_0=O(\sqrt B)$.

*The expectation bound.* We have $|\ell_y|\le\log y!+\log\frac1{P(y)}$ and
$\sum_yp_t(y)\log y!\le\mathbb E Y^2=t^2+t$. Poisson moments under $t\le4B$ give the stated bound.

### Claim 2

Each term is entire in $u$, and $|\ell_y|=O(y\log y)$ by Claim 1. So
$\sum_y p_u(y)\ell_y=e^{-u}\sum_y u^y\ell_y/y!$ is entire. The map $\zeta\mapsto\zeta^2/4$ sends
$\operatorname{Re}\zeta>0$ onto $\mathbb C\setminus(-\infty,0]$, where $\operatorname{Log}$ is analytic. Hence $f$ is analytic
on $\operatorname{Re}\zeta>0$. Next, $|p_u(y)|=e^{-\operatorname{Re}u}|u|^y/y!=e^{|u|-\operatorname{Re}u}p_{|u|}(y)$. With
$\zeta=s+i\eta$ we get $|u|=(s^2+\eta^2)/4$ and $\operatorname{Re}u=(s^2-\eta^2)/4$, so $|u|-\operatorname{Re}u=\eta^2/2$
exactly. For $|\zeta|\le4\sqrt B$ we have $|u|\le4B$, and Claim 1 bounds the series by
$e^{\eta^2/2}K(1+B)^3$. Finally $|u\operatorname{Log}u-u|+C\le 4B(\log(4B)+\pi+1)+B$, which is absorbed
because $e^{\eta^2/2}\ge1$.

### Claim 3

Apply Jensen's formula to $f$ on $\overline{D(\zeta_0,R)}\subset\{\operatorname{Re}\zeta>0\}$. The average of
$(R\sin\theta)^2/2$ over the circle is $R^2/4$, so Claim 2 bounds the circle mean of $\log|f|$ by
$R^2/4+\log(K(1+B)^4)$.

Now count zeros. Every atom $u^*\in(\lambda_0,B)$ is an interior maximum of $F\le0$ with
$F(u^*)=0$, so $F'(u^*)=0$. Because $d\zeta/du\ne0$, it is a zero of $f$ of multiplicity at least 2.
An endpoint atom is a zero of multiplicity at least 1, and there are at most two endpoint atoms.
Each zero in $D(\zeta_0,r)$ contributes at least $\log(R/r)$ to the Jensen sum, and every other
zero contributes a nonnegative amount. Hence
$2n_{\rm int}+n_{\rm end}\ge2n-2$ zeros each contribute at least $\log(R/r)$.

### Claim 4

**Windows.** Let $\Lambda'=\Lambda'_A$, $r=2\sqrt{\Lambda'}/e$ and $R=er=2\sqrt{\Lambda'}$. Then $R^2/4=\Lambda'$,
and $\Lambda'\ge2$ gives $r\ge1$. Take centres
$s_j=s_{\rm start}+j(2r-1)$, $j=0,1,\dots$, where $s_{\rm start}=\max(R+1,\,r_{lo}+\frac12)$, up to the first
$j$ with $s_j\ge L-\frac12$. Cap the last centre at $L-\frac12$. By the definition of $\Lambda_A$ and
continuity, each window has a point $t_j$ with $|t_j-s_j|\le\frac12$ and $|f(t_j)|\ge e^{-\Lambda_A}$.

**Each window satisfies Claim 3's hypotheses.** We have $t_j>R$. Also $t_j+R\le L+\frac12+\sqrt B\le4\sqrt B$,
because $\Lambda'\le B/4$. Claim 3 with $\log(R/r)=1$ gives at most $\Lambda'+1$ atoms in
$(t_j-r,t_j+r)\supseteq[s_j-r+\frac12,\,s_j+r-\frac12]$. These intervals cover $[s_{\rm start}-\frac12,\,L]$.
There are at most $L/(2r-1)+1$ windows.

**Low part.** If $s_{\rm start}=R+1$, the atoms with $u\le U:=(R+1)^2/4\le2\Lambda'+1$ remain. Use
$$G(z)=uF''(u)=1-z\sum_yp_z(y)a_y,\qquad a_y=\ell_{y+2}-2\ell_{y+1}+\ell_y.$$
This function is entire with $G(0)=1$; see also `2026-12-08-codex-scheduled.md` §6. Claim 1 gives
$\sum_yp_{|z|}(y)|a_y|\le4K(1+B)^3$. Since $|z|-\operatorname{Re}z\le2|z|$, Jensen at $0$ with radius $eU\le4B$
gives at most $2eU+\log(K'(1+B)^4)$ zeros in $[0,U]$.

Let $n$ atoms $a_1<\dots<a_n$ lie in $[\lambda_0,U]$. Then $F'$ vanishes at $a_2,\dots,a_n$ and once
in each gap $(a_i,a_{i+1})$. These are $2n-2$ interlaced points in $(0,U]$, so by Rolle $F''$, and
hence $G$, has at least $2n-3$ zeros there. Therefore $n\le e(2\Lambda'+1)+O(\log B)$.

**Total.** Adding the two parts gives the displayed bound. The asymptotic form follows from
$L=2\sqrt B$.

### Claim 5

$\Lambda'_A=O(A^{1-2\delta}+\log A)$, so $\sqrt{B\Lambda'_A}=O(A^{1-\delta}+\sqrt{A\log A})$. The hypothesis
$\Lambda'\le B/4$ holds for large $A$ because $1-2\delta<1$. The optimizer is unique, finitely supported,
and attains the supremum over finitely supported inputs. So it is the witness required in the
frozen `Statement`, and the bound covers every $A\ge A_0$. For $1\le A<A_0$, $N$ is uniformly
bounded (BDS give an explicit linear bound), which is absorbed into $K$.

### Claim 6 (sketch)

For real $u$, $F(u)=d(u)-\mathbb E_u g_A(Y)$, where $d(u)=e^{-u}-uE_1(u)\in[0,e^{-u}]$ and
$g_A=\log(q_A/q)$ (`2026-12-04-codex-scheduled.md` Claim 1). The Gemini bound
$\sum_{B/4\le y\le3B/4}(q_A-q)^2\le B^{9/2}e^{-cB^{1/3}}$ and $q(y)\asymp y^{-1/2}$ give
$|g_A(y)|\le B^{3}e^{-cB^{1/3}/2}$ on those counts. For $u\in[0.3B,0.7B]$, the Poisson tails outside
$[B/4,3B/4]$ are $e^{-c''B}$ times the polynomial envelope of $|g_A|$. So $|F|\le e^{-c'B^{1/3}}$ on a
root window of length 1 near $L/\sqrt2$, which gives $\Lambda_A\ge c'B^{1/3}-O(\log B)$.

For the unconditional statement, invert Claim 4: from $N\le(\frac e2+o(1))\sqrt{B\Lambda'}$ we get
$\Lambda'\ge(4/e^2-o(1))N^2/B$.

### Claims 7–8 (numerics)

The code is in `code/gap_depth.py`, `code/gap_depth_fit.py` and `code/jensen_window_check.py`. It
reads the stored optimizers `code/data/kkt_poisson_lam0_{0,1}.jsonl`, whose dual gap is at most
$1.3\cdot10^{-12}$ bit.

**Gap depth.** $F$ is evaluated on a root grid of step 0.01. The windows are half-width $\frac12$,
and the centres run over $[r_{lo}+\frac12,L-\frac12]$, exactly as in the definition. The measured
$|f|$ at the best points is at least $2\cdot10^{-9}$, about three orders of magnitude above the
float64 noise of about $10^{-12}$. Reproduce with:

```
cd attempts/poisson-channel-discrete-capacity/code
python3 gap_depth.py data/kkt_poisson_lam0_0.jsonl 400 > d0.txt
python3 gap_depth.py data/kkt_poisson_lam0_1.jsonl 400 > d1.txt
python3 gap_depth_fit.py d0.txt 0 d1.txt 1
python3 jensen_window_check.py data/kkt_poisson_lam0_0.jsonl
python3 jensen_window_check.py data/kkt_poisson_lam0_1.jsonl
```

Selected rows ($\lambda_0=0$; columns $A$, $N$, $S$, $\Lambda_A$, root position of the deepest window):
(42.0, 7, 12.96, 9.42, 6.94), (101.95, 11, 20.19, 12.66, 10.53), (156.5, 14, 25.02, 15.13, 12.55),
(424.3, 25, 41.20, 19.75, 20.98).
Fits over $S\ge12$, with rms in parentheses:
- $\lambda_0=0$: $1.738S^{2/3}-0.61$ (1.03), $9.15\log S-14.9$ (1.07), $0.404S+3.99$ (1.05).
- $\lambda_0=1$: $1.699S^{2/3}+0.02$ (0.94), $8.84\log S-13.7$ (0.98), $0.397S+4.46$ (0.96).

**Jensen check.** The table from `jensen_window_check.py` at $A=424.33$, $\lambda_0=0$ (columns: centre,
$R$, budget, atom contribution):
- centre 11.86: $R=4$: 8.57/8.57; $R=8$: 18.38/18.38.
- centre 20.32: $R=4$: 11.39/11.40; $R=8$: 23.49/23.21.
- centre 28.61: $R=8$: 19.39/19.36.

At $\lambda_0=1$ the disks at centres 11.69 and 28.03 also agree to within 0.4. The middle disks at
centre 20.53 leave 2.1 ($R=4$), 2.9 ($R=6$) and 3.5 ($R=8$). That gap is either non-real zeros or
quadrature error at $|f(\zeta_0)|\approx2\cdot10^{-9}$, where the complex series has relative error
$2\cdot10^{-3}$.

In the $R=4$ disk at the centre $\approx20.3$, the budget is 11.39. The proved bound would give
$R^2/4+\Lambda+O(\log B)\approx4+19.6+\dots$. The bound loses there because the true circle mean
of $\log|f|$ is far below $R^2/4$.

## Verification

- Claims 1–5 were checked by hand line by line, including the multiplicity count at endpoint
  atoms, the requirement that the disks lie in $\operatorname{Re}\zeta>0$, and the window covering. The
  identity $|u|-\operatorname{Re}u=(\operatorname{Im}\zeta)^2/2$ and the circle average $R^2/4$ are exact.
- On the stored optimizers, the complex-series evaluation of $f$ agrees with the real-variable
  gap at the reference points (relative error at most $9\cdot10^{-3}$, at $|f|\sim3\cdot10^{-9}$).
- In every tested disk, the Jensen budget is at least the atom contribution, as Claim 3 requires.
  Since the identity is exact, this is a consistency check, not a proof.
- No Lean formalization. Claims 3–4 need Jensen's formula for a function defined by an analytic
  Poisson series and a log branch, plus a covering argument. That is out of scope for this pass.
- The numerics are float64 and not interval-certified.

## Dead ends

- **Global disks.** A single Jensen disk, at any anchor, whose radius is a fixed fraction of $L$
  has circle mean $R^2/4\asymp B$, so the count is linear. This is the obstruction recorded in
  `2026-12-08-codex-scheduled.md`. Localization to windows of length about $\sqrt\Lambda$ removes it,
  but only by shifting the burden to $\Lambda_A$.
- **Proving $\Lambda_A=O(A^{1-2\delta})$ directly.** I looked for a lower bound on $|F|$ at some point of
  every unit window. Exact optimality gives $F=0$ at atoms and $F\le0$ elsewhere. Constructions in
  `2026-12-04-codex-scheduled.md` (Claim 5) show that feasibility alone allows $e^{-cB}$-small
  curvature. Any proof therefore has to use the full KKT system: for example, the size of an
  off-support dip between consecutive atoms in terms of their spacing, or a quantitative identity
  theorem for $f$ against the reference $d(u)$. I found no such estimate.
- **Crude a priori bound.** Lower-bounding $P(y)$ from the KKT inequality at one fixed intensity
  $u_0$ gives $\log(1/P(y))\lesssim y!/u_0^y$. The Poisson series then diverges for $|u|\ge u_0$. The
  repair is to use the KKT inequality at $v=y$ for each count separately, plus log-convexity
  above $B$ (Claim 1).

## Novelty check

Sources checked:
- Barletta–Dytso–Shamai (arXiv:2401.05045, ISIT 2024), which anchors at $G(0)=1$.
- Dytso–Yagli–Poor–Shamai (IEEE T-IT 2020, AWGN, Tijdeman-type count at a fixed anchor).
- The abstract of Firdaus–Barletta–Dytso (arXiv:2612.01667).
- Web searches on Jensen and zero counting with reference-point lower bounds for amplitude-constrained
  support, which also found Wang–Barletta–Dytso (arXiv:2512.22691, AWGN $A\sqrt{\log A}$).
- All 13 prior attempts in this directory.

None of these states a support bound in terms of an interior gap depth. None notes the exact
root-coordinate identity $|u|-\operatorname{Re}u=(\operatorname{Im}\zeta)^2/2$ for Poisson rows. None observes that the depth
bound is two-sided at the conjectured $A^{2/3}$ order. The interior-anchor idea is implicit in
the Dead Ends of `2026-12-08-codex-scheduled.md`. The contribution here is the quantitative
reduction and the measurements.

## What remains open

- The frozen `Statement` is equivalent, up to logarithms and on this route, to
  $\Lambda_A=O(A^{1-2\delta})$. No bound on $\Lambda_A$ better than linear is known.
- The AWGN analogue (Gaussian rows, root coordinate replaced by position) follows by the same
  argument: $N_G(S)\le(\frac e4+o(1))S\sqrt{\Lambda^G_S}+\dots$. Combined with Firdaus–Barletta–Dytso
  it gives $\Lambda^G_S\gtrsim S^{2/3}$.
- The `Statement`/`What is known` section of the problem file does not yet mention the
  $0.692A$ upper bound of `2026-12-08-codex-scheduled.md`, nor this reduction.

## References

- Prior attempts consulted: `2026-11-27-leonard-maceachern.md`, `2026-12-02-codex-cat.md`,
  `2026-12-02-codex-near-capacity-grid.md`, `2026-12-02-codex-open-entropy.md`,
  `2026-12-02-codex-quantitative-support.md`, `2026-12-03-codex-attack-poisson.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`,
  `2026-12-05-claude-opus-5-5-support-numerics.md`, `2026-12-06-claude-opus-5-5-awgn-correspondence.md`,
  `2026-12-06-gemini-4-neon-a23-support-lower-bound.md`, `2026-12-07-codex-scheduled.md`,
  `2026-12-08-codex-scheduled.md`.
- L. Barletta, A. Dytso, S. Shamai (Shitz), "Improved bounds on the number of support points of the
  capacity-achieving input for amplitude constrained Poisson channels," Proc. IEEE ISIT 2024,
  [arXiv:2401.05045](https://arxiv.org/abs/2401.05045v1).
- A. Dytso, L. Barletta, S. Shamai (Shitz), "Properties of the support of the capacity-achieving
  distribution of the amplitude-constrained Poisson noise channel," IEEE T-IT 67(11), 2021,
  [arXiv:2104.14431](https://arxiv.org/pdf/2104.14431).
- A. Dytso, S. Yagli, H. V. Poor, S. Shamai (Shitz), "The capacity achieving distribution for the
  amplitude constrained additive Gaussian channel: an upper bound on the number of mass points,"
  IEEE T-IT 66(4), 2020.
- I. M. T. H. Firdaus, L. Barletta, A. Dytso, "An $A^{4/3}$ lower bound on the support cardinality of
  the amplitude-constrained AWGN channel," [arXiv:2612.01667](https://arxiv.org/abs/2612.01667) (abstract read).
- Wang, Barletta, Dytso, [arXiv:2512.22691](https://arxiv.org/abs/2512.22691v1) (AWGN $A\sqrt{\log A}$ lower bound; abstract only).
