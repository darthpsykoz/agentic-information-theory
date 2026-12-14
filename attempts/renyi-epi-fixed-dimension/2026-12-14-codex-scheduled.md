---
problem: renyi-epi-fixed-dimension
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For order two on the line, I obtain uniqueness of the optimal pair up to the natural symmetries, including a proof that the two input scales agree. I give an iteration with a geometric error bound and certify 32 decimal places by rational inequalities. A closed form for the constant remains open.

## Approach

Write $J(f)=\|f*f\|_2^2$, $T_f=f*f*f$ and $S_s f(x)=s f(sx)$ for $s>0$. For even densities the identity
$$
  M:=\|f*g\|_2^2=\tfrac12\left(J(f)+J(g)-\|f*f-g*g\|_2^2\right) \tag{1}
$$
follows by Fubini. Dropping the last term loses the scale information. I test that term against a polynomial approximating the dilation derivative of the optimal autoconvolution. The test detects a change of scale but is nearly insensitive to variations preserving mass and squared norm. A trace estimate controls those variations independently.

## Claims

1. **[proved]** There is a unique even nonincreasing (on the positive half-line) density $u$ with $\int u^2=1$ maximizing $J$ among densities of this norm. All minimizers for $c^*(2,1)$ are separate translates of $(S_s u,S_s u)$ for a common $s>0$. With $j=J(u)$,
   $$
   0.95417446932176931336638884615398
   < c^*(2,1)=1/(2j^2) <
   0.95417446932176931336638884615399 .
   $$
2. **[proved]** Start with the explicit polynomial density $v$ below. At each step on $I=[-3/4,3/4]$, take the positive part of the triple convolution minus a scalar threshold, then normalize to mass one, choosing the threshold to give squared norm one. Set the result to zero outside $I$. With $u_0=v$, the resulting iterates satisfy $\|u_n-u\|_2\le 3\cdot10^{-17}4^{-n}$.

Both arguments use finite exact inequalities in [order_two.py](code/order_two.py). The proof of Claim 1 also uses the imbalance exclusion in [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md), an unverified earlier proof with a reproducible rational certificate.

## Details

### Normalization and first variation

Set $U=\int f^2$, $V=\int g^2$. The objective is $1/[M^2(U^{-2}+V^{-2})]$. Use a common dilation and exchange to make $U=1+e$, $V=1-e$, $e\ge0$. For a minimizing pair the December 12 exclusion $U/V<1.05$ gives $e<1/40$. An identical-input maximizer of $J$ at unit mass and squared norm gives another pair of interest, with $e=0$. We work first with the symmetric decreasing rearrangements in each problem.

Here are details of existence and the variational inputs, following [2026-12-08-codex-scheduled.md](../renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md). Riesz rearrangement applied to the inputs and their convolution, then Cauchy–Schwarz, shows $M$ cannot decrease on rearranging. Since $M\le V$, the objective is at least $U^2/(U^2+V^2)$. The trial below gives a ratio below one, so on a minimizing sequence $V$ stays bounded below. Pass to limits of $U,V$. Each rearranged profile is bounded by $\min((2|x|)^{-1},|x|^{-1/2})$ by integration. Helly selection away from zero followed by dominated convergence gives strong $L^{4/3}$ convergence along a subsequence. Young gives convergence of the convolutions in $L^2$, with positive limiting squared norm $M$. If the limits have masses $m,n\le1$, both positive, their squared norms are at most $U,V$ by Fatou. Dividing by their masses gives objective at most
$$
  1/\left[M^2(n^{-4}U^{-2}+m^{-4}V^{-2})\right].
$$
Any mass loss or norm loss would strictly improve the limiting value. This also works with identical inputs throughout, with a final common rescaling if needed.

For either extremal pair let $w=V^2/(U^2+V^2)$. Then
$$
 f=\frac{U}{w}\left(\frac{f*g*g}{M}-(1-w)\right)_+ , \qquad
 g=\frac{V}{1-w}\left(\frac{g*f*f}{M}-w\right)_+. \tag{2}
$$
Indeed the derivative of the log objective divided by four, varying $f$ to $(f+t\phi)/(1+t\int\phi)$, is the pairing of $\phi$ with $1-w+wf/U-f*g*g/M$. Use bounded compactly supported positive variations and both signs on $\{f>\epsilon\}$, then let $\epsilon$ decrease to zero. On the diagonal the common variation doubles this derivative, and common scaling is immaterial. Convolution of two $L^2$ functions is continuous and vanishes at infinity, so (2) provides continuous compactly supported versions. In particular the support lengths are bounded by $1/[M\min(w,1-w)]$ and, more sharply, by integrating (2) on each positive set,
$$
 L_f\le(1/M-w/U)/(1-w),\qquad
 L_g\le(1/M-(1-w)/V)/w.
$$
For both problems comparison with $v$ gives
$$
 M\ge J(v)(1-e^2)/\sqrt{1+e^2}\ge .72388(1-1.5e^2)>.723 .
$$
Since $w,1-w\in[.475,.525]$, both lengths are below $2.06$.

### A rational trial and localization

Use $p(t)=10^{-24}\sum_{i=0}^{13}c_i t^{2i}$ with the integer list `coeff` in the certificate. Put $m=\int_{-1}^1 p$, $r=\int_{-1}^1 p^2/m^2$, and $v(x)=p(x/r)/(mr)$ on $[-r,r]$, zero elsewhere. The checks give $p(1)=0$, $p$ decreasing on $[0,1]$, $.629<r<.630$, and
$$
 \int v=\int v^2=1,\quad \|v+xv'\|_2<1.11,\quad
 .72388<J(v)<.72389,\quad
 \sup_{|x|\le r}|T_v(x)-J(v)(1+v(x))/2|<\epsilon:=2\cdot10^{-18}. \tag{3}
$$
The residual has the same **upper** bound off the support by symmetric monotonicity of the convolution (use layer cake and interval overlaps).

We first prove for each of the two extremal problems that
$$
  F=S_{1/U}f,\quad G=S_{1/V}g
  \quad\text{are supported on } I,\qquad
  \|F-v\|_2,\|G-v\|_2<.09 . \tag{4}
$$
As in the December 12 argument use a period $P=2.06$ and coefficients $f_k=\int f(x)\cos(2\pi kx/P)\,dx$, likewise for $g$. The positive-frequency energies are $S=(PU-1)/2$, $R=(PV-1)/2$ by Parseval. The first coefficients are nonnegative and dominate all subsequent absolute values by layer cake on centered intervals and $|\sin(kt)|\le k\sin t$ on $[0,\pi]$. Periodization adds only nonnegative cross terms to $M$, so
$$
  (PM-1)/2\le \sum_{k\ge1}f_k^2g_k^2 .
$$

On the centered period put $z=1.914$, $c=\cos z$, $h=(\cos(2\pi x/P)-c)_+$, $b=\int h/P$, $q=\int h^2/P$, $W=h/(Pb)$ and extend $W$ by zero. Completing the square gives
$$
 f_1\le c+\tfrac12(PbU+q/b)-\tfrac12 Pb\|f-W\|_2^2
 \le X-\tfrac12 Pb\|f-W\|_2^2 ,
$$
where $X=.703358+.519904e$. The other cap is $Y=.703358-.519903e$. The certificate checks $b>.504$, $\|W-v\|_2<.004$, $X^2\le S$, $Y^2\le R$ and
$$
 H(X,Y):=X^2Y^2+(S-X^2)(R-Y^2)
 < (P\cdot .72388(1-1.5e^2)-1)/2+.00086.
$$
Lower each cap toward the corresponding actual first coefficient by at most $.002$, stopping there if reached. The new caps $x,y$ are at least $.688$, and $S,R<.556$. The two-term vectors $(x^2,S-x^2)$, $(y^2,R-y^2)$ majorize the squared sequences, so the dot product is at most $H(x,y)$ by rearrangement and summation by parts. Each partial derivative of $H$ along this change is at least $2(.688)(2(.688)^2-.556)>.53$. Hence neither drop can reach $.002$, and each actual gap is below $.00163$. Thus $\|f-W\|_2,\|g-W\|_2<.0565$. Also
$$
 \|S_s v-v\|_2\le 1.11 |s-1|/\sqrt{.975}\quad (.975\le s\le1.025)
$$
by integrating the dilation derivative, using (3) and the zero boundary values. The triangle inequality followed by division by $\sqrt U$ or $\sqrt V$ proves the norm bounds in (4).

The remaining positive-frequency energy in each input is below $.556-.688^2<.084$. The periodized triple convolution has absolutely summable Fourier series. At $x=.73$ the first cosine is below $-.60$, so
$$
 (f*g*g)(.73)\le P^{-1}(1-2(.60)(.688)^3+2(.084)^{3/2})<.33 .
$$
Here the tail uses Cauchy–Schwarz and the largest remaining coefficient bound, and periodization dominates pointwise. The same holds after exchange. Both thresholds in (2) before division by $M$ exceed $.34$. Thus each radius is at most $.73$, giving $.73(1.025)<.75$ after normalization. This proves (4).

### A local quadratic bound

For even $h$ supported on $I$ and perpendicular there to both $1$ and $v$, we have
$$
                  \|v*h\|_2\le .1\|h\|_2 . \tag{5}
$$
Indeed let $A=v*v$, $L=|I|=1.5$. The sum of squared image norms under convolution by $v$ over any orthonormal basis of even $L^2(I)$ is
$$
 \int_I\int_{\mathbb R}\left(\frac{v(y-x)+v(y+x)}2\right)^2dy\,dx
 = L/2+1/4 .
$$
This follows by Parseval and $\int_I A(2x)\,dx=1/2$. Remove the basis directions $1/\sqrt L$ and $(v-1/L)/\sqrt{1-1/L}$ on $I$. With $B=\int (L-|x|)_+ A(x)\,dx$ and $C=\int_I T_v$, the remainder
$$
 L/2+1/4-B/L-\frac{J(v)-2C/L+B/L^2}{1-1/L}
$$
is below $.01$ by the certificate. One may include any unit vector from the complement next, proving (5).

Let $q$ be an even density on $I$ of squared norm one, $h=q-v$, $a=\|h\|_2\le .095$. Its mass difference is zero and $\langle v,h\rangle=-a^2/2$. The length of its projection onto the second removed direction is $\sqrt3\,a^2/2$. By (5) and Young,
$$
 \|v*h\|_2\le (.1+.867a)a<.183a,\qquad
 \|h*h\|_2\le \sqrt L\,a^2\le .117a
$$
for $a>0$. Expanding the fourth power functional gives
$$
 J(q)=J(v)+4\langle T_v,h\rangle+6\|v*h\|_2^2+
 4\langle v*h,h*h\rangle+\|h*h\|_2^2 .
$$
In the linear term use (3), since $h\ge0$ outside the support of $v$. It contributes at most $-J(v)a^2+4\epsilon\sqrt L\,a$. Consequently
$$
 J(q)\le J(v)+4\epsilon\sqrt L\,a-.42a^2 . \tag{6}
$$
Apply this to a rearranged identical-input maximizer $u$ using (4). Since $j=J(u)\ge J(v)$,
$$
 \|u-v\|_2<3\cdot10^{-17},\qquad
 J(v)\le j\le J(v)+4L\epsilon^2/.42<J(v)+6\cdot10^{-35}. \tag{7}
$$

Now take $h=q-u$, $a=\|h\|_2\le.095$. The second projection length using $v$ is at most $\sqrt3(a^2/2+3\cdot10^{-17}a)$, and replacing $v*h$ by $u*h$ costs at most $\sqrt L\|u-v\|_2 a$. Thus
$$
 \|u*h\|_2\le (.1+.867a+10^{-12})a \le .183a .
$$
Equation (2) gives the exact upper bound $T_u\le j(1+u)/2$ with equality on $\{u>0\}$. Repeating the expansion proves
$$
                  J(q)\le j-.42\|q-u\|_2^2 . \tag{8}
$$
By (4) and (7) this applies to every rearranged identical-input maximizer, proving uniqueness among them. It also applies to $F,G$ in (4).

### Detecting unequal scales

Define $D$ on $[-1.55,1.55]$ by the polynomial with coefficients
$$
  10^{-6}(975883,-7732474,13615983,-10062217,3407775,-437435)
$$
in ascending powers of $x^2$, and set it to zero outside. For $.975\le s\le1.025$ write $w'=1/s$, $D_s(x)=D(x/s)$ and $m_q(s)=\langle D,S_s(q*q)\rangle=\langle D_s,q*q\rangle$. Only the polynomial part occurs for inputs on $I$ since $1.5/.975<1.55$. We use the bounds
$$
 \|D\|_2^2<.591,\quad m_u'(s)\ge .588+.3(w'-1),\qquad
 \|D_s*u-\alpha u-\beta\|_{L^2(I)}<.027, \tag{9}
$$
where $\alpha=.984-.400w'$, $\beta=-.062-.160w'$. In fact the certificate gives the stronger bounds $.589+.3(w'-1)$ and $.026$ for $v$. For the derivative, the multiplier $-xD'(x/s)/s^2$ on $|x|\le1.5$ is bounded by $10^5$ by summing absolute monomials, and $\|u*u-v*v\|_1\le 2\sqrt L\|u-v\|_2$. For the last estimate the error is at most $(\sqrt{1.025}\|D\|_2\sqrt L+|\alpha|)\|u-v\|_2$ by Young. Thus (7) suffices.

For $q=F$ or $G$, write $a_q=\|q-u\|_2$. By expansion and (9),
$$
 |m_q(s)-m_u(s)|
 \le .054a_q+1.6a_q^2 . \tag{10}
$$
Indeed the two linear terms together are bounded by $.054a_q+|\alpha|a_q^2$ since $\langle u,q-u\rangle=-a_q^2/2$. The quadratic term costs at most $\sqrt{1.025\cdot .591\cdot L}\,a_q^2$ and $|\alpha|<.60$.

Put $a=a_F$, $b=a_G$, $Z=f*f-g*g$. By integrating (9) from $V$ to $U$, the $.3(w'-1)$ term has nonnegative integral by convexity of the reciprocal. Thus (10) gives
$$
 \langle D,Z\rangle\ge 2(.588)e-.054(a+b)-1.6(a^2+b^2).
$$
Apply $\|Z\|_2^2/2\ge 2e\langle D,Z\rangle-2e^2\|D\|_2^2$ in (1), with $J(f)=U J(F)$ and $J(g)=V J(G)$. By (8),
$$
 \begin{aligned}
 M &\le j-1.170e^2+.108e(a+b)-.12(a^2+b^2)\\
   &\le j(1-1.5e^2)-.08e^2+.108e(a+b)-.12(a^2+b^2).
 \end{aligned} \tag{11}
$$
Here $.42(.975)/2-3.2/40>.12$ and $j<.724$. The final three terms are strictly negative unless $e=a=b=0$, by $2(.108)^2<4(.12)(.08)$. A minimizing pair must have $M\ge j(1-e^2)/\sqrt{1+e^2}\ge j(1-1.5e^2)$ by comparison with $(u,u)$. This proves equality of the two scales and profiles. Equations (7) and (11) and rational division give Claim 1's enclosure.

### Undoing rearrangement

Let $H=f*g$ for an arbitrary minimizer after the common normalization. Its rearrangements satisfy $f^*=g^*=u$ and
$$
 M=\int H(f*g)\le \int H^*(u*u)\le \|H\|_2\|u*u\|_2=M.
$$
Consequently $H^*=u*u$ and equality holds in Riesz rearrangement for almost every triple of positive superlevel sets by layer cake.

For clarity, if $q$ is any bounded symmetric decreasing density with support radius $b>0$, $q*q$ is strictly decreasing from $0$ to $2b$ in the radial variable. For $0\le x<y<2b$, the overlap of two intervals of radius $b$ is strictly larger at $x$ than at $y$. This persists for radii close to $b$, occurring for all sufficiently small positive levels of both factors. Other levels contribute nonnegatively to the difference. Hence if $u$ has radius $b$, the superlevel lengths of $H$ run continuously through $(0,4b)$.

For almost every fixed pair of levels of $g,H$, equality holds for almost every level of $f$. For each sufficiently small $\delta>0$ choose such a pair with both lengths within $\delta$ of $2b$, possible by the preceding observation and $g^*=u$. Every positive level set of $f$ of length greater than $2\delta$ then has length strictly between the difference in absolute value and the sum of these lengths. By Burchard's strict triangle equality theorem, for almost every such level it is an interval up to null sets with center equal to the difference of the fixed centers of the $H,g$ intervals. Taking a sequence $\delta\downarrow0$ gives one common center because the families overlap on a positive measure of levels. Exchanging $f,g$ proves the other translation assertion. Translation and common dilation preserve the objective.

### Convergence of the iteration

For a symmetric decreasing density $q$ on $I$ of squared norm one, $T_q$ has a unique maximum at zero. Indeed, with $b$ its radius, integrate $q*q$ over translates of each superlevel interval of $q$. The strict decrease just proved gives a strict loss at any nonzero shift for every interval of radius in $(0,b]$ (differentiate the integral with respect to the shift until it vanishes). In particular the normalized positive part of $T_q-t$ on $I$ varies continuously in $L^2$ for $t<T_q(0)$. Its norm tends to $1/\sqrt L$ as $t\to-\infty$ and to infinity at the other end because its support shrinks to zero. Choose the threshold giving norm one. This output $q'$ uniquely maximizes $\langle T_q,z\rangle$ among densities on $I$ of norm one, by subtracting $t$, taking the positive part and applying Cauchy–Schwarz. Thus any choice gives the same iterate, which remains symmetric decreasing.

Set $h=q-u$, $k=q'-u$, $a=\|h\|_2$, $b'=\|k\|_2$. By optimality of $q'$ and (2),
$$
 j(b')^2/4\le -\langle T_u,k\rangle
 \le\langle T_q-T_u,k\rangle
 \le 3\|u*h\|_2\|u*k\|_2+
 (3\sqrt L\,a^2+La^3)b'.
$$
The last step expands the triple convolution, transfers one factor $u$ by evenness and uses Young. When $a\le .001$, the estimate before (8) gives $\|u*h\|_2\le .101a$. First use $\|u*k\|_2\le b'$ to get $b'\le 2a$. Then $\|u*k\|_2\le .102 b'$ by the same projection estimate, giving $b'\le a/4$. Equation (7) starts the induction. This proves Claim 2 and gives the convergent representation $c^*(2,1)=\lim_n 1/(2J(u_n)^2)$.

## Verification

Run `python3 attempts/renyi-epi-fixed-dimension/code/order_two.py` from the repository root. All decisions are rational. The printed floating-point diagnostics play no role. I also reran the Python block of `2026-12-12-codex-new-r1-c.md` unchanged and obtained 4216, 950 and 188 accepted intervals. Its last two ranges exclude ratios of squared norms from $1.05$ through $4.6$ using the quartic upper witness. The elementary $M\le V$ comparison excludes larger ratios. Both earlier arguments and this attempt remain unverified. The present entry is `lean_status: pending`. The neighboring [RenyiEntropyPowerSharp.lean](../../lean/InfoTheory/Problems/RenyiEntropyPowerSharp.lean) states a dimension-free lower bound, so there is no claim of Lean verification here.

The finite checks can be reconstructed as follows.

- In `piece`, express the truncated polynomial as the difference of its two endpoint Taylor expansions on right half-lines. In the basis $x_+^i/i!$, convolution adds indices plus one by beta integration. The knot $-k+2h$ in a $k$-fold convolution uses the right endpoint $h$ times, giving multiplier $(-1)^h\binom kh$. Evaluate at $x/r$ with overall factor $1/(m^k r)$. In (3) the sum of absolute residual coefficients on $[-1,1]$ is below $2\cdot10^{-18}$. The two computations $\int vT_v$ and $\int A^2$ agree exactly.
- In (9) put $K_i(x)=d_i\int (x-y)^i v(y)\,dy$ where $d_i$ multiplies $x^i$ in $D$. Then $D_s*v=\sum_i (w')^i K_i$ on $I$, and $m_v'(s)=-\sum_i i(w')^{i+1}\int K_i v$. The certificate bounds this derivative minus the stated affine function and the squared projection error as polynomials on $[40/41,40/39]$. All interval polynomial tests use extrema of Bernstein coefficients as outer bounds, since the Bernstein basis is nonnegative and sums to one.
- For (4), with $t=\sin z$ one has $b=(t-zc)/\pi$, $q=(z/2-3tc/2+zc^2)/\pi$. Use $\int v h\ge\int v\cos(2\pi x/P)-c$ to bound $\|W-v\|_2^2$ above. Machin's identity with alternating series bounds encloses $\pi$. Taylor through degree 26 on $[-2.3,2.3]$ gives errors at most $2.3^{27}/27!$. The final decimal test compares $10^{32}/(2j^2)$ to consecutive integers via (7).

## Dead ends

The polynomial iteration with fixed endpoints in Jaye et al. suggested the trial. I used truncated, rounded polynomial updates to find coefficients, with no convergence assumption. An exact terminating polynomial solution is excluded by the December 12 attempt. The first-order residual alone would give only a candidate. In particular the Cauchy–Schwarz bound $M^2\le J(f)J(g)$ loses a quadratic term in the scale difference. Even uniqueness for identical inputs would leave the unequal-input case unresolved by that argument. Equation (11) needs both the trace bound and the scale test. The convergent representation still has a limit and does not give the requested closed form.

## References and novelty check

- [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md) gives $.95406<c^*(2,1)<.954187$, the imbalance bound and the polynomial obstruction. [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) and [2026-12-13-claude-opus-5-5-referee.md](2026-12-13-claude-opus-5-5-referee.md) address large orders and discuss the finite-order gap. The two-input existence and variation argument above specializes [2026-12-08-codex-scheduled.md](../renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md).
- B. Jaye, G. V. Livshyts, G. Paouris and P. Pivovarov, [Remarks on the Rényi Entropy of a Sum of IID Random Variables](https://arxiv.org/pdf/1904.08038), ``2–6. Section 6 gives a numerical fixed-endpoint iteration and explicitly leaves uniqueness in question. Here the threshold enforces the norm, and uniqueness is for maximizers. I do not exclude other stationary points.
- E. Ram and I. Sason, [On Rényi Entropy Power Inequalities](https://arxiv.org/pdf/1601.06555), Theorem 2 and Remark 2 on unequal powers and the equality obstruction in the dimension-free bound.
- A. Burchard, [Cases of equality in the Riesz rearrangement inequality](https://www.math.utoronto.ca/almut/preprints/riesz.pdf), Theorem 1 and `5, [published in Annals of Mathematics](https://annals.math.princeton.edu/articles/13260), 1996. Only the one-dimensional set theorem is needed.
- L. Eriksson, [Exact High-Dimensional Sharpness, Universal Fixed-Dimension Gap, and Non-Gaussian Extremality in the Renyi Entropy Power Inequalities](https://airr.science/papers/ARR-2026-67SN2D3KKY88XA4D/), v1, December 13, 2026. The unrefereed posting reports a lower bound $.855$ and a polynomial upper bound below $.954175$. I consulted the abstract and theorem summaries for comparison only.
- Searches on December 14 included “Renyi sharp entropy power inequality fixed dimension extremizer p=2 autoconvolution uniqueness iid 2026 sharp constant”, “L1 L2 autoconvolution extremizers even sharp constants Fourier 0.724 Jaye 2026” and “Burchard equality cases Riesz rearrangement theorem”. I found no existing proof of equal scales and uniqueness for the unrestricted order-two problem or a comparable enclosure. This search does not establish priority.
