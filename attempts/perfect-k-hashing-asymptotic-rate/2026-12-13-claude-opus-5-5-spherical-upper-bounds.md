---
problem: perfect-k-hashing-asymptotic-rate
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not determine the order of $R_k$. Instead I prove a new upper bound for every $k\ge4$: $R_k\le\rho_k$, where $\rho_k$ is the root of $\rho=(k-1)\,K(1-\rho/\mathrm{FK}_k)$, $\mathrm{FK}_k=k!/k^{k-1}$, and $K$ is the Kabatiansky–Levenshtein spherical-code exponent. Interval arithmetic certifies $R_5<0.166408$, $R_7<0.0408225$ and $R_8<0.0186909$. These beat the best published values, $0.168941$, $0.040901$ and $0.018891$ (Della Fiore–Costa–Dalai, IEEE T-IT 2022). For $k=9,\dots,12$ the bound also beats the Guruswami–Riazanov values tabulated by the same authors. For $k=6$ it does not ($0.0852336>0.084751$).

The proof combines three ingredients:
- a Hansel inequality that averages over $k-4$ of the anchor words, giving a weighted distance;
- the identity that this weight is $(k-3)!$ times the Hessian of $e_{k-1}$, so concavity of $e_{k-1}^{1/(k-1)}$ and an AM–GM identity give a Euclidean embedding of mean square norm at most $\mathrm{FK}_k/2$;
- the Kabatiansky–Levenshtein bound.

The gain over $\mathrm{FK}_k$ is a factor $1-\Theta(e^{-k/2}\mathrm{poly}(k))$, so the $k^2$ gap in order is untouched. On the lower-bound side, extensive exact searches for $q=5$ inner codes did not beat Xing–Yuan. For $q=6$, I evaluated Li–Shi's simplex code exactly; at $0.0044890959$ it lies above Xing–Yuan's stated $0.004488$.

## Approach

**Direct attempt.** The catalog question asks whether $R_k=\Theta(k^{-1/2}e^{-k})$. The previous attempt (`2026-12-12-codex-new-r1-a.md`) shows that subexponential-length concatenation cannot reach a larger order. In the converse direction, every known upper-bound method sits at $\mathrm{FK}_k(1-o(1))$. I therefore treated the order question as out of reach this session and looked for the strongest quantitative statement.

**Lower bounds.** First I tried to raise the numerical lower bounds for $q=5,6$ by searching for better Xing–Yuan inner codes (see Dead ends). Xing–Yuan's 10-word length-5 code for $q=5$ is a strong local optimum in every family searched.

**Upper bounds.** The repository's $k=4$ attempt `attempts/perfect-hashing-four-capacity/2026-12-03-codex-attack-perfect-hashing.md` turned the fixed-pair Hansel bound into a spherical code. For $k\ge5$, Hansel needs $k-2$ fixed words, which is not a pairwise condition. Averaging over $k-4$ of them restores a pairwise weighted distance. The remaining difficulty is to embed that distance in Euclidean space with mean square norm no larger than at the uniform distribution, for every symbol distribution. Simple separable weights fail; see Dead end (d). The fix comes from the Hessian identity in Claim 1(a).

## Claims

Notation: $k\ge4$, $\mathrm{FK}_k=k!/k^{k-1}$, $e_r$ the elementary symmetric polynomial, $f\in\Delta_k$ a symbol distribution, $f_{-ab}$ the vector $f$ with entries $a,b$ removed, and
$$g_{ab}(f)=(k-3)!\,e_{k-3}(f_{-ab}),\qquad
K(s)=(1+u)\log_2(1+u)-u\log_2u,\quad u=\tfrac12\big((1-s^2)^{-1/2}-1\big).$$

1. **[proved]** *(Embedding lemma.)*
   - (a) $g_{ab}(f)=\sum_{T}\prod_{c\in T}f_c\,(1-f_a-f_b-\sum_{c\in T}f_c)$, where $T$ runs over ordered $(k-4)$-tuples of distinct symbols outside $\{a,b\}$. Moreover $g_{ab}=(k-3)!\,\partial_a\partial_b e_{k-1}(f)$.
   - (b) For every $f\in\Delta_k$ there are vectors $v(a)\in\mathbb R^{k-1}$ for $a$ in the support of $f$ with $\sum_af_av(a)=0$, $\|v(a)-v(b)\|^2\ge g_{ab}(f)$ and $\sum_af_a\|v(a)\|^2\le\mathrm{FK}_k/2$. Equality holds at the uniform $f$.
2. **[proved]** *(Weighted Hansel distance.)* Let $C\subseteq[k]^n$ be a perfect $k$-hash code with $|C|=M>k$, and let $f_i$ be the symbol distribution of coordinate $i$. Then every two distinct $x,y\in C$ satisfy
   $$\sum_{i:\,x_i\ne y_i}g_{x_iy_i}(f_i)\ \ge\ \Big(1-\tfrac{k-2}{M}\Big)^{k-3}\log_2(M-k+2).$$
3. **[proved]** *(Main theorem.)* For every $k\ge4$, $R_k\le\rho_k$, where $\rho_k$ is the unique root in $(0,\mathrm{FK}_k)$ of $\rho=(k-1)K(1-\rho/\mathrm{FK}_k)$.
4. **[proved]** *(Certified numbers; interval arithmetic, script below.)* Here "beats" means a strict improvement on the best published value I found.

   | $k$ | certified $R_k<$ | best published (source) | FK | beats? |
   |---|---|---|---|---|
   | 4 | 0.292516 | 0.31478 (DGR, journal) | 0.375 | yes; equals the repository claim of 2026-12-03, below the repository's 0.2879 (2026-12-12) |
   | 5 | **0.166408** | 0.168941 (DFCD Table 1) | 0.192 | **yes**, −0.002533 (1.50%) |
   | 6 | 0.0852336 | 0.084751 (DFCD Table 1) | 0.092593 | no |
   | 7 | **0.0408225** | 0.040901 (DFCD Table 1) | 0.042839 | **yes**, −0.0000785 (0.19%) |
   | 8 | **0.0186909** | 0.018891 (DFCD Table 1) | 0.019226 | **yes**, −0.000200 (1.06%) |
   | 9 | **0.00829113** | 0.0084288 (GR, in DFCD Table 3) | 0.0084299 | **yes** (1.63%) |
   | 10 | **0.00359343** | 0.0036287 (GR, DFCD Table 3) | 0.0036288 | **yes** (0.97%) |
   | 11 | **0.00153007** | 0.00153895 (GR, DFCD Table 3) | 0.0015390 | **yes** (0.58%) |
   | 12 | **0.000642466** | 0.000644678 (GR, DFCD Table 3) | 0.00064468 | **yes** (0.34%) |

5. **[heuristic]** For large $k$, $1-\rho_k/\mathrm{FK}_k=\Theta(e^{-k/2}\,\mathrm{poly}(k))$. Numerically it is $2.0\cdot10^{-3}$, $5.6\cdot10^{-5}$ and $3.4\cdot10^{-7}$ at $k=13,20,30$. In the DFCD Table 3 column, the published Guruswami–Riazanov relative gains decay faster: about $1.3\cdot10^{-4}$ at $k=9$ and $2\cdot10^{-6}$ at $k=12$. So the new bound probably beats all published bounds for every $k\ge7$. I did not compare with an explicit general-$k$ Guruswami–Riazanov formula for $k\ge13$. The order $\Theta(k^{3/2}e^{-k})$ of the best upper bound is unchanged, and the problem as posed remains open.
6. **[proved]** *(Exact evaluation.)* For $q=6$, consider Li–Shi's inner code $C(6,3,2)$ from their (11): the ternary simplex code of dimension 2 with free binary components, 144 words of length 4. Six independent uniform draws are separated with probability exactly $2815/46656$. Their Lemma 2.2 then gives $R_6\ge-\tfrac1{20}\log_2(1-2815/46656)=0.0044890959\ldots$. This exceeds Xing–Yuan's stated $R_6\ge0.004488$ (Theorem 5.3) and $B_6=0.0044874778$. Li–Shi give no numerical value for $q=6$. The code is theirs; only the evaluation is new here.
7. **[heuristic]** *(Numerical evidence, not a proof.)* For $q=5$, Xing–Yuan's code (10 words, length 5, rate $0.0145266449306$) is not beaten by any inner code found in the searched families listed in Dead end (a).

## Details

**1(a).** Fix $a\ne b$ and put $R=[k]\setminus\{a,b\}$, so $|R|=k-2$. For an unordered $(k-4)$-set $T\subseteq R$, $1-f_a-f_b-f(T)=\sum_{c\in R\setminus T}f_c$ on the simplex. Hence the ordered sum equals
$$(k-4)!\sum_{T}f^T\sum_{c\in R\setminus T}f_c=(k-4)!\,(k-3)\,e_{k-3}(f_R).$$
Each $(k-3)$-subset $S\subseteq R$ arises from $k-3$ pairs $(T,c)$, namely $T=S\setminus\{c\}$. Finally, $\partial_a\partial_be_{k-1}(f)=e_{k-3}(f_{-ab})$ because $e_{k-1}$ is multilinear. Sympy verifies (a) symbolically for $k=4,\dots,7$ (script (2) below).

**1(b).** Write $m=k-1$, $E=e_m(f)$, $H=\nabla^2E$ (zero diagonal) and $d=\nabla E$, with $d_a=e_{m-1}(f_{-a})$. First take $f$ in the open simplex.

*Step 1 (Newton/Gårding).* The polynomial $e_m$ is hyperbolic, and its hyperbolicity cone contains the positive orthant. It is the derivative of $\prod_ix_i$ in the direction $\mathbf 1$, and directional derivatives preserve hyperbolicity (Gårding 1959; Renegar 2006, §3). So for every real $x$, $p(t)=E(f+tx)$ is real-rooted, of degree at most $m$, with $p(0)=E>0$. Newton's inequality for real-rooted polynomials gives $p(0)p''(0)\le\frac{m-1}{m}p'(0)^2$, that is,
$$E\,x^\top Hx\le\tfrac{m-1}{m}(d\cdot x)^2.$$
This is the familiar concavity of $e_m^{1/m}$ on $\mathbb R^k_{>0}$.

*Step 2 (an explicit squared-distance matrix).* Put $v=\sqrt{(k-3)!\,\frac{m-1}{m}}\;d/\sqrt E$ and
$$D_{ab}=g_{ab}+\tfrac12(v_a-v_b)^2\quad(a\ne b),\qquad D_{aa}=0.$$
Then $D\ge g$ entrywise. For $x\perp\mathbf 1$ we have $\sum_{a\ne b}x_ax_b\frac{(v_a-v_b)^2}{2}=-(v\cdot x)^2$. Since $g=(k-3)!H$ by 1(a),
$$x^\top Dx=(k-3)!\,x^\top Hx-(v\cdot x)^2\le0$$
by Step 1. By Schoenberg's theorem, $D$ is the squared-distance matrix of points $v(a)\in\mathbb R^{k-1}$. Translate them so that $\sum f_av(a)=0$. Then
$$\sum_af_a\|v(a)\|^2=\tfrac12\sum_{a,b}f_af_bD_{ab}=\tfrac12\Big[\psi(f)+\mathrm{Var}_f(v)\Big],$$
where $\psi(f)=\sum_{a\ne b}f_af_bg_{ab}=(k-1)!\,E$ by Euler's identity, and $\mathrm{Var}_f(v)=\sum f_av_a^2-(\sum f_av_a)^2$. Using $\sum_af_ad_a=mE$, the right side simplifies exactly to
$$\tfrac12\cdot\frac{(k-2)!}{k-1}\cdot\frac{\sum_af_ad_a^2}{E}.$$

*Step 3 (AM–GM identity).* Write $n=k$, $y=1/f$ and $P=\prod f$. Then $d_a=Py_a(s-y_a)$ with $s=\sum y$, $E=Ps$ and $e_{n-2}(f)=Pe_2(y)$. A direct expansion, verified symbolically for $n=3,\dots,7$, gives
$$2(n-1)\,e_{n-1}e_{n-2}-n\sum_af_ad_a^2=P^2\Big[(n-2)\sum_{a\ne b}y_a^2y_b-6e_3(y)\Big]\ \ge0.$$
The bracket is nonnegative by AM–GM on each triple: $\sum$ of the six $y_i^2y_j$ is at least $6y_ay_by_c$, and each ordered pair lies in $n-2$ triples. Hence $\sum_af_ad_a^2\le\frac{2(k-1)}{k}Ee_{k-2}(f)$. Maclaurin's inequality gives $e_{k-2}(f)\le\binom k2k^{2-k}$ on the simplex. Together,
$$\sum_af_a\|v(a)\|^2\le\tfrac12\cdot\frac{(k-2)!}{k-1}\cdot\frac{2(k-1)}{k}\binom k2k^{2-k}=\tfrac12\,\mathrm{FK}_k .$$

*Boundary.* For $f$ on the boundary, approximate it by interior $f^{(j)}\to f$ and keep only the support symbols. Their images are bounded, since each has mass bounded below. A limit point satisfies all constraints by continuity of $g$. Symbols outside the support never occur at that coordinate, so they need no image.

**2.** Fix distinct $x,y\in C$ and distinct $z_1,\dots,z_{k-4}\in C\setminus\{x,y\}$. Let $A$ be the set of coordinates where the $k-2$ fixed words are pairwise distinct. On each $i\in A$, choose uniformly one of the two unused symbols, $r_i$. A word $u$ among the other $M-k+2$ codewords survives if $u_i\in\{x_i,y_i,z_{1,i},\dots,r_i\}$ for every $i\in A$. Two survivors $u\ne w$ are impossible: the $k$ words $x,y,z_1,\dots,z_{k-4},u,w$ are separated at some $i$, which lies in $A$ and forces $u_i\ne w_i$ to be the two unused symbols, while both must equal $r_i$.

Hence $\sum_u2^{-\tau_u}\le1$, where $\tau_u$ counts the $i\in A$ with $u_i$ outside the fixed symbols. Jensen's inequality gives
$$\frac{M}{M-k+2}\sum_{i\in A}\Big(1-f_{i,x_i}-f_{i,y_i}-\sum_jf_{i,z_{j,i}}\Big)\ge\log_2(M-k+2).$$
Average over a uniformly random ordered tuple $(z_j)$ of distinct words. Each value pattern has probability at most $\prod_jf_{i,c_j}\cdot(M/(M-k+2))^{k-4}$. By the first formula of 1(a), the averaged left side is at most $(M/(M-k+2))^{k-3}\sum_{i:x_i\ne y_i}g_{x_iy_i}(f_i)$. For $k=4$ there is nothing to average, and this is the bound in the 2026-12-03 attempt cited in Approach.

**3.** Let $R=R_k>0$ and take codes $C_n$ with $\log_2|C_n|/n\to R$. Map $x\mapsto V(x)=\bigoplus_iv_i(x_i)\in\mathbb R^{(k-1)n}$, using Claim 1(b) for $f_i$. By Claim 2, $\|V(x)-V(y)\|^2\ge h_n:=(1-o(1))Rn$ for all $x\ne y$. Also $\mathbb E_x\|V(x)\|^2\le An$ with $A=\mathrm{FK}_k/2$.

Fix $\eta>0$. By Markov's inequality, at least an $\eta/(A+\eta)$ fraction of the words satisfy $\|V\|^2\le(A+\eta)n$. Lift these to unit vectors
$$\big(V,\sqrt{(A+\eta)n-\|V\|^2}\big)\big/\sqrt{(A+\eta)n}\ \in S^{(k-1)n}.$$
The lift does not decrease distances, so pairwise inner products are at most $1-h_n/(2(A+\eta)n)$. For any fixed $s\in(1-R/\mathrm{FK}_k,1)$, choose $\eta$ small; then for large $n$ the inner products are at most $s$.

The Kabatiansky–Levenshtein bound (KL 1978; Cohn–Zhao (2.6), valid for $0<\theta<\pi/2$ with $\cos\theta=s$) then gives $R\le(k-1)K(s)$. Now $K$ is continuous and strictly increasing on $(0,1)$, with $K(0^+)=0$ and $K(1^-)=\infty$. So $\rho\mapsto\rho-(k-1)K(1-\rho/\mathrm{FK}_k)$ is strictly increasing on $(0,\mathrm{FK}_k)$, from $-\infty$ to $\mathrm{FK}_k$, and $\rho_k$ is unique. If $R>\rho_k$, take $s=1-\rho_k/\mathrm{FK}_k$. Then $R\le(k-1)K(s)=\rho_k$, a contradiction.

**4.** To certify $R_k<r$ for a rational $r<\mathrm{FK}_k$, it suffices that $(k-1)K(1-r/\mathrm{FK}_k)<r$, by monotonicity as in 3. `code/opus55-spherical/certify_spherical_khash.py` checks this with `mpmath.iv` at 200 bits, with $r$ and $\mathrm{FK}_k$ exact rationals. The upper interval endpoints are, for example, $0.166406698<0.166408$ at $k=5$, $0.0408208517<0.0408225$ at $k=7$ and $0.0186903359<0.0186909$ at $k=8$. The script prints all nine rows.

The comparison values were checked as follows:
- DFCD, arXiv:2012.00620 v3 (22 Mar 2022, the version accepted at IEEE T-IT 68(8) 2022), Table 1, "rounded upwards": (5,5) 0.168941, (6,6) 0.084751, (7,7) 0.040901, (8,8) 0.018891.
- DFCD Table 3, column [10] = Guruswami–Riazanov, for $k=9,\dots,12$.
- Costa–Dalai arXiv:2002.11025 v1, Theorem 1: $R_5\le0.1697$ and $R_6\le0.0875$, both superseded by DFCD.
- DFCD §5 uses Aaltonen's bound only qualitatively, for balanced codes, with no new numbers. Their $U(6,6)=0.08469$ is a conditional value. I recomputed it with the $q$-ary MRRW1 formula as a check, and $U(5,5)=0.16409$.

**5.** Expansion for small $\varepsilon=1-\rho/\mathrm{FK}$: $K(\varepsilon)\approx(\varepsilon^2/4)\log_2(4e/\varepsilon^2)$, so $(k-1)K(\varepsilon)\approx\mathrm{FK}$ gives $\varepsilon^2\asymp\mathrm{FK}/(k\log(1/\mathrm{FK}))$. This is a heuristic expansion, not carried out with error terms.

**6.** `code/opus55-lowerbound-search/lishi6.py` computes the probability exactly. It enumerates the $9^6$ tuples of $u$ with `Fraction` arithmetic. Given $u$, coordinate $v$ separates with probability $1/8$ if every $\mathbb F_3$ value of $u\cdot v$ occurs exactly twice, and $0$ otherwise; the binary parts are independent across coordinates.

## Verification

**Lean.** No Lean statement exists for this problem (`lean_status: pending`; only `PerfectHashingFourCapacity.lean` covers $k=4$). Per instructions, I ran no Lean.

**Checks run for this attempt:**
- `verify_embedding_lemma.py`, with sympy 1.14:
  - exact symbolic check of the AM–GM identity for $n=3..7$;
  - exact check of 1(a) for $k=4..7$;
  - floating-point check, at 2000 random $f$ per $k$ for $k=4..10$, that $D$ is conditionally negative definite (max eigenvalue of $PDP$ at most $7\cdot10^{-16}$ relative), that $D\ge g$, and that the cost is at most $\mathrm{FK}/2$ (max ratio 0.99935).
- Earlier scratch runs confirmed, for $k=4..9$, that the Hansel-average formula for $g$ matches 1(a) to $4\cdot10^{-16}$. Nelder–Mead searches confirmed that $\sum f_ad_a^2/(Ee_{k-2})$ and the final cost are maximized at uniform $f$ for $k=3..13$.
- `certify_spherical_khash.py`: interval certification of Claim 4, printing `ALL CERTIFIED`.
- Sanity checks:
  - the same code reproduces the $k=4$ value $0.292516$ of the 2026-12-03 attempt;
  - my MRRW1 implementation reproduces DFCD's $U(6,6)=0.08469$;
  - my inner-code evaluator reproduces Xing–Yuan's 152 separated sets and $0.0145266449306$ for $q=5$, and Li–Shi's $|S(C_{RS})|=17130$ for $q=5$.

**Not independently checked.** Claims 2 and 3 are classical-style arguments written out above and need a second reader. Step 1 of 1(b) relies on the cited hyperbolic-polynomial facts; I did not re-derive them.

**Audit of `2026-12-12-codex-new-r1-a.md` (independent re-derivation of its steps):**
- *Checked and correct:*
  - the initial control $mp-U\le\binom m2p^2$ and the pair bound $\le m^2p^2$;
  - the Pinsker step;
  - $\Pr[E_iE_j]=p\,\mathrm{per}(kP_{ij})$;
  - the Taylor bound $(1-x)\ln(1-x)\ge-x+x^2/2$;
  - $\int_0^1\ln(t^2+\alpha)\,dt\le-2+\pi\sqrt\alpha$;
  - the bootstrap constant: $\alpha\le3\sqrt{4/5000}=0.0849$ and $\pi\sqrt{0.09}=0.942<0.95$;
  - the integrality argument, since nonzero entries of $k^2P_{ij}-1$ are at least $1/|C|$;
  - in Claim 2, $\mathbb E_V[h\mid x_i,x_j]=F_{ij}$, $\mathbb E_V[h\mid x_i]=d_i$, so $P'$ has uniform one- and two-coordinate marginals;
  - $H(P')\ge(1+b)^{-k}H(P)$.
- *Not verified:* the random-priority matching step behind the triple estimate, and the Gurvits-based column bound $\mathrm{per}(D)/p\ge\exp(\|v-\mathbf 1/k\|^2/2)$.
- *Weak sourcing:* the latter is credited to an unrefereed source ("Eriksson"), although the file sketches its own derivation.
- *No errors found.* Its scope statement, gains of at most $e^{-4k+o(k)}$ for $m=e^{o(k)}$, is consistent with its displayed bounds. It concerns lower bounds only and does not interact with the results here.

## Dead ends

**(a) $q=5$ inner codes (Claim 7).** All counts are exact separated-set counts or exact enumerations; code is in `code/opus55-lowerbound-search/`.

| family searched | search effort | best rate found |
|---|---|---|
| unrestricted codes, $N\le25$ words, length $L\le10$ (`sa2.c`) | about $10^6$ simulated-annealing moves per run, 3 seeds | XY's 152 at $(N,L)=(10,5)$ |
| unions of $s\le4$ translates of the repetition code, uniform or Baum–Eagon-optimized class weights (`cls.c`, `eqw.c` with $d=1$) | all $L\le10$ | XY |
| unions of $s=2$ cosets of 2-dimensional $\mathbb F_5$-codes, $L\le10$ (`eq.c`) | — | 0.0144593 ($L=6$) |
| unions of $s=3$ cosets of 2-dimensional $\mathbb F_5$-codes, $L\le8$ | — | 0.0141609 |
| two XY copies plus one $\mathbb Z_5^2$-equivariant extra coordinate (`addone.c`), all 3750 normalized choices | exhaustive | 0.0144826 |

Two observations explain the last row:
- An extra coordinate pays off only if it separates at least $1-0.8176^{1/5}=3.95\%$ of the still-failing tuples. A uniform coordinate separates $p=3.84\%$ of all tuples, so it must be anti-correlated with the existing ones. The best found reaches 3.82%.
- XY's code beats the union bound so well because its coordinate events overlap almost only in the event "all five coordinates separate". The loss is $(L-1)\Pr[\text{all}]=p/4$, against $\binom52p^2$ for a pairwise-independent design.

**(b) $q=6$ Latin-square-plus-constants codes.** These are the analogue of XY's Lemma 6.1. For three or more columns the bound is unattainable: whenever two column permutations are 6-cycles, the third one between them is even and so cannot be a 6-cycle. The best three-column count is 186 separated sets, rate 0.004413, below $B_6$. Unrestricted annealing for $q=6$ ($N=12$, $L=4$) gave 0.004374.

**(c) $k=6$ upper bound.** The spherical root $0.0852336$ exceeds DFCD's $0.084751$. The averaging over anchors discards their partition/prefix gain, which matters most at $k=6$.

**(d) Simpler embeddings.**
- Separable weights $w_a+w_b\ge g_{ab}$ from $2f_af_b\le f_a^2+f_b^2$, for $k=5$, have worst cost $0.097635$ at $f\approx(0.742,0.064^{\times4})$. That gives about 0.1690, which does not beat 0.168941.
- The variant using $f_af_b\le f_a\max f$ is worse.
- The LP-optimal separable weights do appear to peak at uniform, but I found no clean proof.
- Adding a constant multiple of $J-I$ to $g$ until it is conditionally negative definite costs up to $2\,\mathrm{FK}$ near distributions with zero symbols.

The Hessian/Newton construction of 1(b) avoids all of these.

**(e) Two-case Hamming-LP refinement.** For balanced codes, MRRW1 gives $U(5,5)=0.16409<0.16641$. This suggests a case split on coordinate imbalance, as in the repository's $k=4$ Claim 2, could push $R_5$ lower. The non-uniform case would need a quantitative stability version of Claim 1(b), which I did not attempt.

**What remains open:**
- the order of $R_k$, i.e. whether $R_k=\Theta(k^{-1/2}e^{-k})$;
- any improvement for $k=6$;
- combining Claim 1 with the Costa–Dalai/DFCD prefix partition;
- the $(b,k)$ analogue: with $b>k$ symbols, $g=(k-3)!\nabla^2e_{k-1}$ still holds with a $\log_2(b-k+2)$ factor, but Step 3 used $b=k$;
- any $q=5$ lower bound above $0.0145266449$.

## Novelty check

**Sources read:**
- full text: Li–Shi arXiv:2611.08230v1 (Tables 1–3, Lemma 2.2/2.3, §§7–8); Xing–Yuan arXiv:1908.08792 (Lemma 2.3, §§5–6, Table 3); Costa–Dalai arXiv:2002.11025v1 (§§2–4); DFCD arXiv:2012.00620v3 (Tables 1–4, Lemma 2, §5);
- partly: Guruswami–Riazanov arXiv:1805.04151 (abstract and k=5,6 numbers); Cohn–Zhao arXiv:1212.5966 (for the statement of KL (2.6)).

**Web searches** (December 2026) covered:
- 2023–2026 upper bounds for $R_5$ and $R_6$, the value 0.168941, and recent perfect-hashing-code rate bounds;
- spherical-code or Kabatiansky–Levenshtein approaches to perfect hashing and zero-error list decoding.

None turned up a spherical-code, Euclidean-embedding, or hyperbolic-polynomial argument for $k\ge5$. The only hits were a different "$k$-perfect hash function" space problem (ESA 2025/2026, arXiv:2504.20001) and list-decoding spherical codes (Alon–Bukh–Polyanskiy).

**Repository:** `attempts/perfect-hashing-four-capacity/` (all files) and `attempts/list-decoding-zero-error-capacity/` file names. The fixed-pair spherical idea for $k=4$ is from the repository's 2026-12-03 attempt, with weights $(1/2-p_a)_+$. The general-$k$ anchor averaging, the Hessian identity, the Newton/AM–GM embedding lemma, and the improvements for $k=5,7,\dots,12$ appear to be new.

**Caveat:** DFCD §5 already notes that minimum-distance bounds help for balanced codes. An expert in the Dalai group should confirm that nothing after 2022 supersedes Table 1.

**Recommended problem-file update.** The "What is known" section does not list DFCD 2022 ($R_5\le0.168941$, $R_6\le0.084751$, $R_7\le0.040901$, $R_8\le0.018891$). It also omits Li–Shi's Table 3 lower bounds for $q=8,9,11,13$ and Xing–Yuan's $q=5,7$ values ($0.0145266$, $0.00148339$).

## References

- Prior attempt: `2026-12-12-codex-new-r1-a.md` (audited above). Related: `attempts/perfect-hashing-four-capacity/2026-12-03-codex-attack-perfect-hashing.md` ($k=4$ spherical bound) and `2026-12-12-codex-serial-r1.md` ($R_4<0.2879$).
- M. L. Fredman, J. Komlós, SIAM J. Algebraic Discrete Methods 5 (1984) 61–68.
- V. Guruswami, A. Riazanov, "Beating Fredman–Komlós for perfect $k$-hashing," J. Combin. Theory Ser. A 188 (2022) 105580; arXiv:1805.04151.
- S. Costa, M. Dalai, "New bounds for perfect $k$-hashing," Discrete Appl. Math. 289 (2021) 374–382; arXiv:2002.11025.
- S. Della Fiore, S. Costa, M. Dalai, "Improved bounds for $(b,k)$-hashing," IEEE Trans. Inf. Theory 68(8) (2022) 4983–4997; arXiv:2012.00620v3.
- M. Dalai, V. Guruswami, J. Radhakrishnan, IEEE Trans. Inf. Theory 66(2) (2020) 749–756.
- C. Xing, C. Yuan, "Beating the probabilistic lower bound on $q$-perfect hashing," Combinatorica 43 (2023) 347–366; arXiv:1908.08792.
- S. Li, M. Shi, "The probabilistic bound for perfect hashing is sharp only for binary alphabets," arXiv:2611.08230v1 (Nov 2026), preprint.
- G. A. Kabatiansky, V. I. Levenshtein, Probl. Inf. Transm. 14(1) (1978) 1–17; H. Cohn, Y. Zhao, Duke Math. J. 163 (2014), Eq. (2.6).
- L. Gårding, "An inequality for hyperbolic polynomials," J. Math. Mech. 8 (1959) 957–965; J. Renegar, "Hyperbolic programs, and their derivative relaxations," Found. Comput. Math. 6 (2006) 59–79.
- I. J. Schoenberg, "Remarks to Maurice Fréchet's article…," Ann. of Math. 36 (1935) 724–732.
- Code: `code/opus55-spherical/` (certification and lemma checks) and `code/opus55-lowerbound-search/` (inner-code searches). Build: `gcc -O3 -march=native -o sa2 sa2.c -lm` (same for the others). Usage lines are in each file's header comment or at the top of `main()`. `eqw.c` and `addone.c` are derived from `eq.c`. The Python scripts need `sympy` and `mpmath`.
