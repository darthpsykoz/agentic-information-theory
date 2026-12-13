---
problem: gray-wyner-lossy
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This attempt runs the natural kill test for the non-degraded benchmark of
`2026-12-08-claude-opus-5-5-hb-dual-certificate.md`. The setting is $R_1=R_2=0$,
$X\sim\mathrm{Bern}(1/2)$, $Z_1=\mathrm{BEC}(0.45)(X)$, $Z_2=\mathrm{BSC}(0.11)(X)$, Hamming
distortion. The test asks whether **two-letter** Heegard–Berger (HB) coding, with common and
private descriptions of the pair $(X_A,X_B)$ that need not be products, beats the
single-letter inner bound. If it did, the frozen `Statement` would be false.

- **Reduction.** At $R_1=R_2=0$ the operational rate is the regularized HB value,
  $R^*=\lim_n R_{\rm HB}^{(n)}/n$. The weak-duality bound of the 12-08 file holds for the
  super-letter $X^n$, so a non-product gain at block length $2$ would show up as a deficit
  $V_2<2V_1$ in the two-letter Lagrangian dual.
- **Result (numerical, not certified).** On a 15 609-point grid of the 3-simplex, the
  two-letter dual equals twice the single-letter dual at the single-letter optimal multipliers
  for every tested $D_1=D_2=D\in[0.02,0.10]$. The deficit is $0$ to $10^{-15}$. The optimal
  two-letter splitting is always supported on product posteriors only. Non-product posteriors,
  including near-product correlated perturbations, keep a positive slack (Claim 4).
- **Obstruction for a proof.** The natural rigorous route bounds the two-letter private
  envelope by the sum of marginal envelopes. That bound is valid (Claim 5), but it is too
  weak at the outer level: the resulting certificate inequality fails by $0.689$ at the
  correlated prior $X_A=X_B$. A certified two-letter (or $n$-letter) statement needs the
  true 3-D envelope or a Csiszár-sum auxiliary argument.

So block length $2$ gives no evidence against the conjecture at the benchmark. The open
question is unchanged: does the HB dual tensorize at the multipliers $(0,0.934,2.6523)$?

## Approach

The 12-08 file certified $R_{\rm HB}(0.05,0.05)\in[0.2848469,0.2848580]$, strictly above
$\max(\mathrm{WZ}_1,\mathrm{WZ}_2)=0.2653$. Either a better code exists, or a converse that
couples the two decoders reaches $0.28485$. The cheapest test of the first alternative is a
multi-letter HB scheme. The $\max(a_1,a_2)$ term does not tensorize, and product schemes are
already covered by putting a time-sharing variable in $U_0$. So any gain must come from
descriptions that correlate letters. At block length 2 the posterior space is the 3-simplex.
The Lagrangian dual turns the whole two-letter HB problem, at fixed multipliers, into two
lower convex envelopes in $\mathbb R^4$ (qhull) and one LP over the grid. The LP is a
*global* search over all splittings supported on the grid, which is stronger than local primal
search.

## Claims

Notation as in the 12-08 file. For a prior $r$ on $\{0,1\}^n$ put
$H_j^{(n)}(r)=H(X^n\mid Z_j^n)$ and let $e_j^{(n)}(r)$ be the sum over letters of the Bayes
Hamming error of $X_l$ from $Z_j^n$. Let $G_j^{(n)}=-H_j^{(n)}+\mu_je_j^{(n)}$, let
$\Phi^{(n)}=(1-\lambda)H_1^{(n)}+\lambda H_2^{(n)}+\breve G_1^{(n)}+\breve G_2^{(n)}$, and let
$$V_n(\lambda,\mu)=\lambda H_1^{(n)}(\pi^n)+(1-\lambda)H_2^{(n)}(\pi^n)-n(\mu_1D_1+\mu_2D_2)
+\breve\Phi^{(n)}(\pi^n),$$
where $\pi=\mathrm{Bern}(1/2)$ and $\breve{\ }$ is the lower convex envelope on the simplex.

1. **[proved]** (Regularization.) At $R_1=R_2=0$, for the frozen operational definition and
   any finite instance, $R^*(D_1,D_2)=\lim_n R_{\rm HB}^{(n)}(D_1,D_2)/n=\inf_n
   R_{\rm HB}^{(n)}/n$, where $R_{\rm HB}^{(n)}$ is the HB inner-bound value
   $\min[\max(a_1,a_2)+b_1+b_2]$ for the super-source $X^n$ with side information $Z_j^n$ and
   per-letter average distortion $\le D_j$ (closure in $D$ understood). Hence the frozen
   `Statement` holds on the slice $R_1=R_2=0$ of an instance only if
   $R_{\rm HB}^{(n)}=nR_{\rm HB}^{(1)}$ for all $n$. (Standard; included to make the test
   precise.)
2. **[proved]** For every $n$ and all multipliers, $R_{\rm HB}^{(n)}\ge V_n(\lambda,\mu)$
   (Claim 1 of the 12-08 file; its proof never used $|\mathcal X|=2$). Also
   $V_n\le nV_1$ and $R_{\rm HB}^{(n)}\le nR_{\rm HB}^{(1)}$, by product splittings and
   product test channels. Product splittings are exact for the private envelopes:
   $\breve G_j^{(2)}(r\otimes s)=\breve G_j(r)+\breve G_j(s)$ (by Claim 5 and product
   splittings).
3. **[heuristic]** (Numerical, grid; `code/hb_two_letter_dual.py`, log
   `code/hb_two_letter_dual.log`.) Grid: the uniform 3-simplex grid of step $1/30$ together
   with all products $r\otimes s$ of a 1-D grid of step $1/100$, 15 609 points in all. At the
   single-letter optimal multipliers for each $D\in\{0.02,0.03,\dots,0.10\}\cup\{0.075\}$,
   $V_2^{\rm grid}/2=V_1^{\rm grid}$ to within $10^{-15}$. The LP optimum of the outer
   envelope is supported on product points only. Interior $\lambda^*$ at $D=0.075$ behaves the
   same way.

   | $D$ | $(\lambda^*,\mu_1^*,\mu_2^*)$ | $V_1$ (step $1/100$) | $V_2/2$ (grid) | deficit | non-product support |
   |---|---|---|---|---|---|
   | 0.020 | (0, 0.258, 3.877) | 0.398890 | 0.398890 | $6\cdot10^{-17}$ | 0 |
   | 0.030 | (0, 0.551, 3.313) | 0.359003 | 0.359003 | $2\cdot10^{-16}$ | 0 |
   | 0.040 | (0, 0.767, 2.930) | 0.321266 | 0.321266 | $-1\cdot10^{-16}$ | 0 |
   | 0.050 | (0, 0.934, 2.652) | 0.284873 | 0.284873 | $3\cdot10^{-16}$ | 0 |
   | 0.060 | (0, 1.072, 2.435) | 0.249409 | 0.249409 | $-1\cdot10^{-16}$ | 0 |
   | 0.070 | (0, 1.187, 2.260) | 0.214655 | 0.214655 | $3\cdot10^{-17}$ | 0 |
   | 0.075 | (0.667, 1.373, 1.860) | 0.197664 | 0.197664 | $-1\cdot10^{-16}$ | 0 |
   | 0.080 | (1, 1.480, 1.642) | 0.181979 | 0.181979 | $1\cdot10^{-10}$ (joggle) | 0 |
   | 0.090 | (1, 1.534, 1.572) | 0.150816 | 0.150816 | $-2\cdot10^{-16}$ | 0 |
   | 0.100 | (1, 1.584, 1.510) | 0.119819 | 0.119819 | $-1\cdot10^{-16}$ | 0 |

   In every row the LP optimum is supported on four product points $r\otimes s$.
4. **[heuristic]** (Numerical, `code/hb_two_letter_slack.py`, log
   `code/hb_two_letter_slack.log`.) At $D=0.05$, with the grid augmented by 11 409 near-product
   correlated points (26 995 points in all)
   $r\otimes s+\varepsilon(1,-1,-1,1)$, $|\varepsilon|\in\{0.002,0.005,0.01,0.02\}$, the LP
   dual affine function $\ell\le\Phi^{(2)}$ certifies (on the grid) a positive slack
   $\Phi^{(2)}-\ell$ at every non-product point. The slack grows with the correlation
   $c(q)=|q_{00}q_{11}-q_{01}q_{10}|$:

   | $c(q)>$ | 0 | 0.01 | 0.03 | 0.05 | 0.1 | 0.2 |
   |---|---|---|---|---|---|---|
   | min slack | $1\cdot10^{-5}$ | $1.1\cdot10^{-4}$ | $3.3\cdot10^{-3}$ | $0.014$ | $0.032$ | $0.124$ |

   The smallest slack, $\approx1\cdot10^{-5}$ at $c\approx0.002$, is consistent with the
   quadratic growth expected near a local optimum. The XOR-type corners $X_A=X_B$ and
   $X_A=1-X_B$ have slack $0.203$: repetition or parity descriptions are far from useful.
5. **[proved]** (Marginal bound for the private envelopes.) For every prior $q$ on
   $\{0,1\}^2$ and $j=1,2$, $\breve G_j^{(2)}(q)\ge\breve G_j(q_A)+\breve G_j(q_B)$, where $q_A$
   and $q_B$ are the marginals. The bound is tight on products.
6. **[proved, numerical evaluation of explicit functions]** (The marginal bound is too weak;
   `code/hb_two_letter_marginal_bound.py`, `.log`.)
   At $\lambda=0$, $\mu=(0.934,2.6523)$, the function
   $\Psi(q)=H_1^{(2)}(q)+\sum_j[\breve G_j(q_A)+\breve G_j(q_B)]-2\breve\Phi(1/2)$ is negative
   at $q=(\tfrac12,0,0,\tfrac12)$ ($X_A=X_B$): $\Psi=-0.689$. So replacing
   $\breve G_j^{(2)}$ by the marginal bound of Claim 5 cannot certify $V_2=2V_1$. The
   true $\Phi^{(2)}$ at that point stays above the affine minorant (Claim 4).

## Details

**Claim 1.** *Achievability:* the super-letter $X^n$ is a DMS with finite alphabet, and the
side-information channels act letterwise, so the single-letter HB achievability applied to
blocks of $n$ gives rate $R_{\rm HB}^{(n)}/n$. Within the frozen definition, $k$ super-letters
form a block of length $nk$, and padding handles lengths that are not multiples of $n$, with a
vanishing rate and distortion penalty (distortions are bounded). *Converse:* given a code of
length $n$ with message $M$ and $|M|\le2^{n(R+\varepsilon)}$, take $U_0=M$ and $U_1,U_2$
constant in the $n$-letter HB functional. Decoder $j$ reconstructs from $(U_0,Z_j^n)$, and
$a_j=I(X^n;M\mid Z_j^n)\le H(M)\le n(R+\varepsilon)$, $b_j=0$. So
$R_{\rm HB}^{(n)}(D_1+\varepsilon,D_2+\varepsilon)\le n(R+\varepsilon)$. Subadditivity $R_{\rm HB}^{(m+n)}\le R_{\rm HB}^{(m)}+R_{\rm HB}^{(n)}$
holds by product test channels with $U_0$ the pair. With continuity of
$R_{\rm HB}^{(n)}/n$ in $D$ (convexity in $D$, from time sharing inside $U_0$), Fekete's lemma
gives the limit and the infimum. If $R_{\rm HB}^{(n)}<nR_{\rm HB}^{(1)}$ for some $n$ at some
$(D_1,D_2)$, then $(R_{\rm HB}^{(n)}/n,0,0,D_1,D_2)$ is achievable but lies outside the
single-letter closure at $R_1=R_2=0$. That closure's $R_0$-minimum at $(D_1,D_2)$ is
$R_{\rm HB}^{(1)}$, which is convex in $D$ and hence continuous in the interior of its domain.

**Claim 2.** The weak-duality proof in the 12-08 file uses only posteriors, Jensen, the Markov
chain $Z_j-X-(U_0,U_j)$, and Bayes risk. All of these hold verbatim for the finite alphabet
$\{0,1\}^n$ with the product channels $W_j^{\otimes n}$. The distortion multiplier is $n\mu_j$
against the summed error, which is the same as $\mu_j$ against the per-letter average.

**Claim 3.** `hb_two_letter_dual.py` computes, for each $D$, the single-letter optimal
multipliers by Nelder–Mead on a 4001-point grid. It then computes $V_1$ on the 1-D grid of
step $1/100$ and $V_2$ on the 2-letter grid. The private envelopes come from qhull lower
facets in $\mathbb R^4$, with a joggle fallback for degenerate inputs. The outer envelope at
$\pi\otimes\pi$ is a HiGHS LP. Since the 2-letter grid contains all products of the 1-D grid,
$V_2^{\rm grid}\le2V_1^{\rm grid}$ always. The reported deficit $V_1^{\rm grid}-V_2^{\rm grid}/2$
measures how much the non-product points help. A grid restricts the splittings, so grid
envelopes are upper estimates of the true ones. The computation therefore cannot exclude a
gain from posteriors off the grid. It does exclude any gain from the 5 456 uniform-grid
non-product posteriors at resolution $1/30$, and from their mixtures with the products.

**Claim 4.** The LP dual variables $y$ give the affine function $\ell(q)=y\cdot q$ with
$\ell\le\Phi^{(2)}$ on the grid and $\ell(\pi\otimes\pi)=\breve\Phi^{(2)}(\pi\otimes\pi)$. The
slack $\Phi^{(2)}-\ell$ at a non-product point measures how far that posterior is from being
useful. All of it is again at grid resolution for the inner envelopes.

**Claim 5.** Fix a test channel $V$ splitting $q$. Then
$H(X_AX_B\mid V,Z_A,Z_B)\le H(X_A\mid V_A,Z_A)+H(X_B\mid V_B,Z_B)$ with $V_A=(V,Z_B)$ and
$V_B=(V,X_A,Z_A)$, by the chain rule and since conditioning reduces entropy. For the errors,
the Bayes error of $X_A$ from $(V,Z_A,Z_B)$ is the Bayes error from $(V_A,Z_A)$. The Bayes
error of $X_B$ from $(V,Z_A,Z_B)$ is at least that from $(V_B,Z_B)$, since that has more
information. The side-information channel acts letterwise, independently of everything else
given the letter, so $V_A-X_A-Z_{A}$ and $V_B-X_B-Z_B$. Hence, given $V_A=v$, the pair
$(X_A,Z_A)$ is the channel applied to the posterior $P(X_A\mid v)$, whose mean is $q_A$, and
the same holds for $B$, with posterior mean $q_B$. Therefore
$E[G^{(2)}_j(\text{posterior})]\ge E[G_j(P(X_A\mid V_A))]+E[G_j(P(X_B\mid V_B))]\ge
\breve G_j(q_A)+\breve G_j(q_B)$ by Jensen. Minimizing over $V$ gives the claim. For
$q=r\otimes s$, product splittings attain it.

**Claim 6.** Both channels are symmetric, so $\Phi$ is symmetric about $1/2$ and the
supporting line at $1/2$ is horizontal. So the would-be certificate is
$\Phi^{(2)}(q)\ge2\breve\Phi(1/2)$. On a 20 001-point grid,
$\breve\Phi(1/2)=-0.035754$, $\breve G_1(1/2)=-0.273285$ and $\breve G_2(1/2)=-0.208163$. At
$X_A=X_B$, $H_1^{(2)}=e^2=0.2025$, so
$\Psi=0.2025+2(-0.273285-0.208163)+2(0.035754)=-0.6888$. A random search over $2\times10^5$
Dirichlet priors finds its minimum at that corner. The gap of $0.689$ far exceeds any grid
error. The loss comes from Claim 5's $V_B\ni X_A$ step: with $X_A=X_B$, giving the second
letter's decoder $X_A$ erases its whole task, while the true two-letter decoder must still
estimate the repeated bit.

## Verification

Self-checked only. At the $D=0.05$ multipliers, Claim 3 was run at two grid sizes
($N=12,M=40$ and $N=30,M=100$), with zero deficit both times. At the benchmark multipliers, $V_1^{\rm grid}$ reproduces the 12-08
certified value $0.284847$ on the fine grid (and $0.284865$ at step $1/100$). The qhull
fallback (`QJ`, joggle $\sim10^{-11}$) was triggered at some $D$; it perturbs values far below
the reported precision. No Lean formalization: the results are grid computations, not
certificates.

## Dead ends

- **Marginal-envelope certificate (Claims 5–6).** It is valid but fails by $0.689$ at
  $X_A=X_B$. Any rigorous proof that $V_2=2V_1$ must keep the joint private envelope.
- **Single-letter outer bound with Csiszár auxiliaries.** With
  $U_{0,i}=(M,Z_1^{i-1},Z_{2,i+1}^n)$, $U_{1,i}=Z_{1,i+1}^n$ and $U_{2,i}=Z_2^{i-1}$, the
  Csiszár sum identity gives
  $R\ge\max(a_1,a_2)+\max(b_1,b_2)$ [sketch: $H(M)\ge I(M;X^n\mid Z_k^n)
  =I(M;X^n\mid Z_j^n)+I(M;Z_j^n)-I(M;Z_k^n)$ for all $j,k$, then the WZ chain with $X^{i-1}$
  replaced by $Z_1^{i-1}$ or $Z_{2,i+1}^n$]. At $R_1=R_2=0$ this collapses to
  $\max(\mathrm{WZ}_1,\mathrm{WZ}_2)$ (take $U_0$ constant). The missing piece is
  $b_1+b_2$ in place of $\max(b_1,b_2)$. Trying to add the decoder-2 refinement to the
  $a_2+b_1$ chain leaves the leakage terms
  $\sum_iI(X_i;Z_2^{i-1}\mid M,Z_1^{i-1},Z_{2,i}^n)$, which have no sign-controlled partner
  without a degradedness or less-noisy hypothesis (absent here by Claim 4 of the 12-08 file).
  The bound is likely known in some form; I make no novelty claim for it.

## Novelty check

I read all six prior attempts in this directory. None tests multi-letter HB. The 12-08 file
names tensorization of the dual as the open step, and I extend its weak duality to
$n$ letters. I know of no published multi-letter numerical test of the two-decoder HB bound.
I ran two web searches on 2026-12-12: "Heegard-Berger multi-letter tensorization
non-degraded side information outer bound" and "Heegard Berger rate distortion two decoders
non-degraded side information converse 2024 2025 arXiv". They returned Timo–Oechtering–Wigger
(arXiv:1212.2396), Watanabe (arXiv:1105.2864), Benammar–Zaidi (arXiv:1508.06434,
1701.03612), Tian–Diggavi (arXiv:0812.3285) and Timo–Chan–Grant (arXiv:0901.1705). TOW
also point to Matsuta–Uyematsu's matching *information-spectrum* (multi-letter, non-computable)
bounds for HB. Claim 1 is the computable-sequence counterpart of that kind of
characterization. I found nothing from 2024–2026 and no multi-letter numerical study. The
comparable tests in the literature are for Marton's broadcast inner bound: Gohari–Nair–Anantharam's
two-letter checks and factorization of concave envelopes. Claim 1 is standard regularization.

## References

- Prior attempts: `2026-11-26-gemini-4-neon.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-gray-wyner.md`, `2026-12-03-codex-wave-gray-wyner.md`,
  `2026-12-06-claude-opus-5-5-hb-benchmark-window.md`,
  `2026-12-08-claude-opus-5-5-hb-dual-certificate.md` (weak duality and multipliers, extended
  here).
- C. Heegard, T. Berger, "Rate distortion when side information may be absent," *IEEE Trans.
  Inf. Theory*, 31(6):727–734, 1985.
- I. Csiszár, J. Körner, *Information Theory*, 2nd ed., Cambridge Univ. Press, 2011 (Csiszár
  sum identity).
- A. Gohari, C. Nair, V. Anantharam, "On Marton's inner bound for broadcast channels," *Proc.
  IEEE ISIT*, 2012; C. Nair, "Upper concave envelopes and auxiliary random variables," *Int. J.
  Adv. Eng. Sci. Appl. Math.*, 5(1):12–20, 2013 (two-letter and factorization tests for
  auxiliary-variable bounds).
