---
problem: log-sobolev-hypercube-sharp
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

This attempt follows up the one direction that
[the 11-30 constant search](2026-11-30-claude-opus-5-5-fei-constant-search.md) (dead end 6)
left "open but unexplored": using the $n=18$ AG(2,3) record gate $g$ (balanced,
$\lambda_R:=H/(I-1)=6.5218457\ldots$) in *biased* Hod-type towers. I give an exact criterion
for when a biased tower of signed copies of a gate beats a given $\lambda$, including
two-type cycles and unbiased inputs (Claim 1). I then use it to show that dead end 6's
"formal $D=6.71$ at $\mu=1/8$" has no tower meaning (Claim 2). Scans of about
$10^4$ sign patterns found no biased tower of record gates that beats $\lambda_R$
(Claims 3–4). Single-type signed towers fall short by at least $0.15$ in leaf-cost units.
Two-type cycles get close to $\lambda_R$ only as the fixed point tends to $0$, where every
known leaf costs more than a dictator. The FEI conjecture and the record are untouched.

## Approach

The 11-30 attempt saw that, with every input of the record at mean $\mu$, Hod's gain
functional $D(g,\mu)$ rises above the leaf cost, but $\mu$ is not a fixed point
($E_\mu[g]\approx2.04\mu$). Two repairs keep $g$ unchanged and only change what is fed in:

- **Signed inputs.** Feed some inputs the dual type $-h(-x)$, of mean $-\nu$, or a fresh
  unbiased variable. This tunes the slope of the bias map so that a fixed point appears.
- **Two-type cycles.** One signed copy of $g$ maps mean $\nu_A$ to $\nu_B$, and a second
  maps $\nu_B$ back to $\nu_A$.

Both are finite-dimensional searches over sign patterns. Each pattern is scored exactly by
Claim 1, apart from the leaf cost.

## Claims

Notation. Inputs $y_i\in\{\pm1\}$ are independent with means $\mu_i$, and $\sigma_i^2=1-\mu_i^2$.
The biased weights of a gate are $w_S=(E[g\prod_{i\in S}(y_i-\mu_i)/\sigma_i])^2$, with
$H(w)$ their entropy in bits. Set $\pi_i=\sum_{S\ni i}w_S$. For a function $f$ put
$\Phi_\lambda(f)=H(f)-\lambda I(f)$ and $\kappa_\lambda(f)=-\Phi_\lambda(f)$ (its "leaf cost").
Write $h_2(t)$ for the binary entropy.

1. **[proved]** (biased multi-type composition criterion)
   - (a) If $f=g(h_1,\dots,h_m)$ on disjoint blocks with $E h_i=\mu_i$, then
     $H(f)=H(w)+\sum_i\pi_i\,\eta(h_i)$ and $I(f)=\sum_i\pi_i\,\iota(h_i)$. Here
     $\eta(h)=(H(h)-h_2(\sigma^2))/\sigma^2$ and $\iota(h)=I(h)/\sigma^2$.
   - (b) Single type. Let $s\in\{-1,0,1\}^m$ and $\nu\in(0,1)$ with $E[g(Y)]=\nu$, where
     $EY_i=s_i\nu$. Let $J=\sum_{s_i\ne0}\pi_i$ and $J_0=\sum_{s_i=0}\pi_i$, both computed at
     these means, and suppose $J>\sigma^2:=1-\nu^2$. Put
     $$D_\lambda=\frac{\sigma^2\,(H(w)-\lambda J_0)-J\,h_2(\sigma^2)}{J-\sigma^2}.$$
     Build the tower by feeding $s_i=+1$ inputs the previous level, $s_i=-1$ inputs its dual,
     and $s_i=0$ inputs fresh variables, starting from a leaf $\ell$ with $E\ell=\nu$ exactly.
     If $\kappa_\lambda(\ell)<D_\lambda$, then $\Phi_\lambda\to+\infty$ along the tower, so
     $C>\lambda$.
   - (c) Two types. For a cycle ($g_A$ on inputs of mean $\pm\nu_B$, $g_B$ on inputs of mean
     $\pm\nu_A$, fixed point $\nu_A=E_A(E_B(\nu_A))$), the same holds with the composite
     quantities
     $H_G=H_A-\lambda J_{0A}+J_A(H_B-\lambda J_{0B}-h_2(\sigma_B^2))/\sigma_B^2$ and
     $J_G=J_AJ_B/\sigma_B^2$, in place of $H(w)-\lambda J_0$ and $J$, at $\sigma_A^2$.
     With $s\equiv0$ in the inner layer this reduces to Hod's single-gate formula. With
     $\nu=0$ it reduces to the O'Donnell–Tan rule $C\ge H/(I-1)$.
2. **[proved]** (dead end 6 of 11-30 does not give a tower) The quantity $6.71$ quoted there
   is $D_\lambda$ at $\mu=1/8$ with all inputs $+$. But $E_{1/8}[g]=0.2514\ne1/8$, so
   1(b) does not apply. The apparent gaps $D-\kappa$ (table below: $+0.26$ at $\mu=1/8$,
   $+1.33$ at $\mu=1/4$) are therefore not evidence for a better constant.
3. **[heuristic]** (numerical; leaf cost is a proxy) **Single-type signed record towers do
   not beat $\lambda_R$.** I scanned 100 structured patterns ($k_c$ core and $k_h$ host
   inputs negated) and 40 hill climbs of single-sign changes over $\{\pm1\}^{18}$ and
   $\{-1,0,1\}^{18}$. The best margin $D_{\lambda_R}-\kappa(\nu)$ found is $-0.1536$, at
   $\nu=0.1476$ ($D=6.2160$). Over $\{\pm1\}$ only, it is $-0.1749$, at $\nu=0.2508$
   ($D=5.7567$; pattern $--{+}^7-^9$). The largest $D$ at any fixed point found was below $\lambda_R$.
4. **[heuristic]** (numerical) **Two-type cycles of signed record gates do not beat
   $\lambda_R$ either.** Thirty hill climbs over $(s_A,s_B)\in\{-1,0,1\}^{36}$ give margins
   $<0$. The best runs drift to $\nu\to0$ ($\nu=0.0012$, $D=6.52180$), where
   $D=\lambda_R-c\nu$ with $c\ge0.037$ in all runs. At such $\nu$, every explicit leaf I
   know costs more than a dictator. For the near-dictator $x_1\vee\mathrm{AND}_k$, at
   $\nu=2^{-k}$, $\kappa-\lambda_R$ is about $(2.5k-8)\nu>0$ for $k\ge4$ (table below).
   The vanishing margins are an artifact of interpolating the proxy linearly to
   $\kappa(0)=\lambda_R$.
5. **[conjectural]** Biased towers can help only with a gate whose bias map *itself* has a
   fixed point near $\nu\approx1/8$–$1/4$ while keeping the record's entropy production.
   In other words, one needs a genuinely biased AG(2,3)-type core (a design-modified
   threshold "$\ge t$ of 9" rather than a majority), not signed copies of the balanced
   record.

## Details

**Claim 1(a)** is the biased composition identity (O'Donnell–Tan, ICALP 2013, Thm 1;
Hod 2018, §3). Expand $g$ in the orthonormal $\mu$-biased basis and substitute
$h_i-\mu_i=\sum_{T\ne\varnothing}\hat h_i(T)\chi_T$. Then
$\hat f(\bigcup_{i\in S}T_i)=\hat g^\mu(S)\prod_{i\in S}\hat h_i(T_i)/\sigma_i$, and distinct
$(S,(T_i))$ give distinct sets because the blocks are disjoint and the $T_i$ are nonempty.
So the spectral law of $f$ is "draw $S\sim w$, then for $i\in S$ draw $T_i$ independently
from $\hat h_i(T)^2/\sigma_i^2$ on $T\neq\varnothing$". Its entropy is
$H(w)+\sum_i\pi_iH(q_i)$, and $H(h)=h_2(\sigma^2)+\sigma^2H(q)$. The influence identity
follows in the same way.

**Claim 1(b).** Write $\psi(h)=(\Phi_\lambda(h)-h_2(\sigma^2))/\sigma^2=\eta-\lambda\iota$.
- A fresh variable has $\Phi=-\lambda$ and $\sigma^2=1$, so $\psi=-\lambda$.
- Duals have the same $H$ and $I$.

By 1(a), the next level satisfies
$\Phi'=H(w)-\lambda J_0+J\psi$ and $\psi'=(H(w)-\lambda J_0-h_2(\sigma^2)+J\psi)/\sigma^2$.
This affine map has slope $J/\sigma^2>1$ and fixed point
$\psi^*=(H(w)-\lambda J_0-h_2(\sigma^2))/(\sigma^2-J)$, so $\psi_k\to+\infty$ iff
$\psi_0>\psi^*$. Substituting $\psi_0=(-\kappa_\lambda(\ell)-h_2(\sigma^2))/\sigma^2$ and
simplifying gives exactly $\kappa_\lambda(\ell)<D_\lambda$. Then $\Phi_k=h_2+\sigma^2\psi_k$
becomes positive, so the level-$k$ function has $H>\lambda I$.

**Claim 1(c).** Composing the two affine maps gives the same affine form for $\psi_A$, with
$(H_G,J_G)$ as stated. The algebra is the same.

**Caveat** (why 1(b–c) is useful only for dyadic $\nu$). A leaf with $E\ell=\nu$ exactly
exists only for dyadic $\nu$. For irrational fixed points one needs Hod's approximation
argument with lexicographic leaves; I did not redo it here. This does not matter for the
negative findings.

**Claim 2 table** (`formal_d.py`, all inputs $+$, $\lambda=\lambda_R$):

| $\mu$ | $E_\mu[g]$ | formal $D$ | $\kappa$ proxy | $D-\kappa$ |
|---|---|---|---|---|
| 0.100 | 0.2021 | 6.6512 | 6.4946 | +0.157 |
| 0.125 | 0.2514 | 6.7102 | 6.4511 | +0.259 |
| 0.250 | 0.4829 | 7.2657 | 5.9354 | +1.330 |

**Leaf-cost proxy.** $\kappa(\nu)$ is the minimum of $\lambda_R I-H$ over the following
leaves, linearly interpolated in $|\nu|$:
- all functions on $\le4$ variables;
- the 5-variable Pareto fronts in `../fei-constant-search/leaves/` (from the exhaustive
  `leaffront.c`).

Values at dyadic $\nu$: $6.5218$ (0), $6.5598$ ($1/16$), $6.4511$ ($1/8$), $6.2258$
($3/16$), $5.9354$ ($1/4$), $5.6364$ ($5/16$), $5.3036$ ($3/8$), $4.5218$ ($1/2$). It is
neither an upper nor a lower bound on the true $\inf_{E\ell=\nu}\kappa_\lambda(\ell)$. This
is why Claims 3–4 are labelled heuristic. A larger leaf at $\nu\approx0.15$ that is cheaper
by $0.154$ than every $\le5$-variable leaf would overturn Claim 3.

**Near-dictator leaves** ($x_1\vee\mathrm{AND}_k$, $\nu=2^{-k}$):

| $k$ | $(\kappa-\lambda_R)/\nu$ |
|---|---|
| 3 | $-0.57$ |
| 4 | $1.45$ |
| 6 | $5.98$ |
| 8 | $10.85$ |
| 10 | $15.84$ |
| 12 | $20.86$ |

## Verification

From `attempts/log-sobolev-hypercube-sharp/code/biased-record/` (numpy only; float64;
outputs stored next to the scripts):

```sh
python3 formal_d.py            > formal_d.txt     # Claim 2 table, leaf family (<1 s)
python3 pattern_scan.py 16 0   > scan_pm.txt      # Claim 3, signs in {+-1}  (~8 s)
python3 pattern_scan.py 24 1 zero > scan_pm0.txt  # Claim 3, signs in {-1,0,1} (~20 s)
python3 cycle_scan.py 30 0     > scan_cycle.txt   # Claim 4 (~100 s)
```

The following checks were run:
- `bcomp.gate_stats` at $\mu=0$ reproduces the record's $H=6.776605309$ and
  $I=261/128$, hence $\lambda_R=6.5218457109230$.
- The $D$ formula agrees with the 11-30 `biased.py`/`lexscan.py` implementation of Hod's
  remark, which was itself cross-checked there against direct Walsh transforms.

The scans are local searches, not exhaustive: $3^{18}$ single-type and $3^{36}$ cycle
patterns exist. Nobody else has reviewed this attempt. No Lean module: the claims are either
a short algebraic identity built on a published composition theorem, or float heuristics.

## Dead ends

1. **Signed copies of the balanced record (single type).** Negating inputs lowers the slope
   of the bias map from $2.04$ until a fixed point appears. But the patterns that create
   one ($k_c=2$ core inputs negated, or mixtures with $0$) lose entropy production.
   $D$ drops below $\lambda_R$ (to $5.76$ at $\nu=1/4$, $6.22$ at $\nu=0.148$) faster than
   the leaf cost drops, leaving a margin of $\le-0.154$.
2. **Two-type cycles.** Cycles avoid the slope problem: the product of the two bias slopes
   can be 1 at small $\nu$. But the hill climbs only find $D\uparrow\lambda_R$ as
   $\nu\downarrow0$, a regime where biased leaves are strictly more expensive than
   dictators. No cycle optimum lies at moderate $\nu$.
3. **Correction of the 11-30 hint.** The large formal gaps $D-\kappa$ at $\mu\in[0.1,0.3]$
   with all-$+$ inputs come entirely from ignoring the fixed-point constraint. Signing
   inputs or cycling to satisfy that constraint destroys them (Claims 3–4).

## References

- Prior attempts read: all ten files in this folder, in particular
  [2026-11-30 constant search](2026-11-30-claude-opus-5-5-fei-constant-search.md) (record
  reconstruction, Claim 3 composition closure, Claim 8 and dead ends 5–6 on biased towers),
  the [degree-threshold](2026-12-08-claude-opus-5-5-degree-threshold.md) file and the codex
  cubic/quartic files (different program: bounded $\mathbb F_2$-degree).
- R. O'Donnell and L.-Y. Tan, "A composition theorem for the Fourier Entropy-Influence
  conjecture," ICALP 2013, arXiv:1304.1347 (biased composition, Thm 1).
- R. Hod, "Improved lower bounds for the Fourier entropy/influence conjecture via
  lexicographic functions," *J. Combin. Theory Ser. A* 160 (2018) 177–199,
  arXiv:1711.00762, §3 (single-gate biased fixed-point towers and the gain $D$).
- Record values: Numaro (2026), doi:10.5281/zenodo.21497769, as replicated in the 11-30
  file.
- Novelty: Claim 1 is a routine multi-type extension of Hod §3 / O'Donnell–Tan Thm 1, and
  I make no novelty claim for it. I found no prior report of biased (signed or cycled)
  towers built from the AG(2,3) record gate. I checked the 11-30 file, its listed 2026
  Zenodo/GitHub records as summarized there, and Hod's paper. The negative findings are
  new only in that sense.
