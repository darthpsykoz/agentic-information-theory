---
problem: randomized-communication-direct-sum
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The problem file reduces the conjecture to $R_\varepsilon(f)=O(\mathrm{IC}_\varepsilon(f))$ via
"$\lim_k R_\varepsilon(f^k)/k=\mathrm{IC}_\varepsilon(f)$". That identity holds for **per-coordinate**
error, but the problem defines $R_\varepsilon(f^k)$ with **global** error. In the problem's own model,
the conjecture sits strictly between two compression statements: it is implied by compression to
$\varepsilon$-error information and implies compression to **zero-error** information
$\mathrm{IC}_0$ (Claims 2–3). These differ per function by an unbounded factor even for a total Boolean
function. For $\mathrm{HD}_{\le1}$ on $n$ bits, $R_{1/3}\le19$ while $\mathrm{IC}_0\ge\log_2n-1$, and the
global-error amortized cost grows like $\log n$ (Claims 4–5). I also update the literature
(Suruga 2026, Sherstov 2026, Mackenzie–Saffidine STOC 2025). The conjecture is not resolved.

## Approach

I first tried to settle the stated question in its exact model: total $f$, public coins, worst-case
cost, and global error for $f^k$. Neither direction became provable in budget (see Dead ends), so I
reworked the reduction the problem file relies on. I checked which compression statement is necessary
and which is sufficient in the global-error model. Then I tested on a concrete total function whether
the two endpoints can differ.

## Claims

Notation. $\mu$ is a distribution on $\mathcal X\times\mathcal Y$. For a protocol $\pi$ with public coins
$R$ and transcript $T$, $\mathrm{IC}_\mu(\pi)=I(X;T\mid Y R)+I(Y;T\mid XR)\le\mathrm{CC}(\pi)$.
$\mathrm{IC}^\mu_\varepsilon(f)=\inf\{\mathrm{IC}_\mu(\pi):\pi\text{ errs w.p.}\le\varepsilon\text{ on every input}\}$.
$\mathrm{IC}_\varepsilon(f)$ is Braverman's prior-free quantity $\inf_\pi\sup_\mu\mathrm{IC}_\mu(\pi)$ over the same
protocols, and $\mathrm{IC}_0$ is its zero-error case. "Global error" means that all $k$ outputs are correct
with probability $\ge 1-\varepsilon$ on every input. "Per-coordinate" means that each output is correct
with probability $\ge 1-\varepsilon$. $\mathrm{HD}_{\le1}^n(x,y)=1$ iff $x,y\in\{0,1\}^n$ differ in at most one
coordinate.

1. **[proved]** (literature status, cited) As of 2026-12-12 the conjecture is open for total
   functions. The amortization identity $\lim_k R_\varepsilon(f^k)/k=\mathrm{IC}_\varepsilon(f)$ is proved for
   **per-coordinate** error: Braverman–Rao distributionally, Braverman (STOC 2012 / SICOMP 2015)
   prior-free. For **global** error, Suruga's 2026 preprint, Thm. 2, gives
   $(1-\varepsilon)\mathrm{IC}_0(f)\le\liminf_k R_\varepsilon(f^k)/k\le\limsup_k R_\varepsilon(f^k)/k\le\mathrm{IC}_0(f)$
   for every relation $f$. It states explicitly that it is open whether any total function has
   $R\gg\mathrm{IC}_0$. Sherstov's 2026 preprint, Thm. 1.1, gives
   $c\,k\,\mathrm{IC}_{\varepsilon/k}(F)\le\mathrm{IC}_\varepsilon(F^k)\le k\,\mathrm{IC}_{\varepsilon/k}(F)$ for every
   Boolean $F$, $\varepsilon\le1/3$, with $c$ absolute. Mackenzie–Saffidine (STOC 2025) refute only the
   *exact* deterministic direct sum $D(f^k)=k\,D(f)$ for total functions, saving a constant factor.
   This does not touch the randomized $\Omega(k\,R(f))$ form.
2. **[proved]** (sufficient condition; standard embedding) For every $f$, $k$, $\mu$, every protocol for
   $f^k$ with per-coordinate error $\varepsilon$, and in particular any global-error-$\varepsilon$ protocol, has
   cost $\ge k\,\mathrm{IC}^\mu_\varepsilon(f)$. Hence if $R_\varepsilon(f)\le C\max_\mu\mathrm{IC}^\mu_\varepsilon(f)$ for all
   total $f$, the conjecture holds with $c=1/C$, for every $k$.
3. **[sketch]** (necessary condition) If the conjecture holds with constant $c$, then
   $R_\varepsilon(f)\le\mathrm{IC}_0(f)/c$ for every total $f$. This uses only the upper half of Claim 1,
   $\limsup_k R_\varepsilon(f^k)/k\le\mathrm{IC}_0(f)$ (Suruga, Prop. 10, a Braverman–Rao-type simulation of
   $\pi^{\otimes k}$ with global simulation error).
4. **[proved]** (the two endpoints differ for a total Boolean function) For $\mathrm{HD}_{\le1}^n$:
   (a) $R_{1/3}(\mathrm{HD}^n_{\le1})\le 19$ (one-way, perfect completeness), so
   $\mathrm{IC}_{1/3}(\mathrm{HD}^n_{\le1})\le19$.
   (b) For $n\ge3$, every zero-error protocol has $\mathrm{IC}_\mu\ge2\log_2n-\log_2(n+1)\ge\log_2n-1$, with
   $\mu$ uniform on ordered pairs at distance exactly 1. Hence $\mathrm{IC}_0(\mathrm{HD}^n_{\le1})\ge\log_2 n-1$.
   (c) (small error) Let $\pi$ announce its output in the transcript and err w.p. $\le\delta\in[0,1)$ on
   every input. Then
   $\mathrm{IC}_\mu(\pi)\ge(1-\delta)\log_2\frac{1-\delta}{\rho_n+\delta}-\frac1{e\ln2}$ with
   $\rho_n=\frac{3n-2}{n^2}\le\frac3n$. Without announced outputs, subtract one more bit.
5. **[sketch]** (conditional on Sherstov Thm. 1.1, or alternatively on Suruga Thm. 2's lower bound or on
   Claim 1 of `2026-12-12-codex-new-r1-g.md`) In the global-error model,
   $R_\varepsilon\big((\mathrm{HD}^n_{\le1})^k\big)\ge c'\,k\,(\log_2\min(n,k)-O(1))$. So
   $\liminf_k R_\varepsilon((\mathrm{HD}^n_{\le1})^k)/k=\Omega(\log n)$, while $\mathrm{IC}_\varepsilon(\mathrm{HD}^n_{\le1})\le19$.
   **The problem file's identity $\lim_k R_\varepsilon(f^k)/k=\mathrm{IC}_\varepsilon(f)$ is therefore false in the
   problem's own (global-error) model.** It must be restated for per-coordinate error, or with
   $\mathrm{IC}_0$ in place of $\mathrm{IC}_\varepsilon$.
6. **[proved]** (no finite-$k$ $\mathrm{IC}_0$ lower bound) No inequality
   $R_\varepsilon(f^k)\ge c\,k\,\mathrm{IC}_0(f)-O(1)$ can hold uniformly in $k\ge1$ and total $f$: at $k=1$,
   $f=\mathrm{HD}^n_{\le1}$ gives $19\ge c(\log_2n-1)-O(1)$, which fails for large $n$. So the necessary
   condition of Claim 3 cannot be turned into a sufficient one through $\mathrm{IC}_0$. Any finite-$k$
   argument must go through $\mathrm{IC}_{\varepsilon/k}$ (Sherstov's form), which moves monotonically from
   $\mathrm{IC}_\varepsilon$ to $\mathrm{IC}_0$ as $k$ grows.
7. **[sketch]** (the strong form fails) The query-complexity strong direct sum
   $R_\varepsilon(f^k)=\Omega(k\,R_{\varepsilon/k}(f))$ (Blais–Brody 2019) has no communication analogue for
   total functions. $R_\varepsilon(\mathrm{EQ}_n^k)=O(k)$ (Huang–Pettie–Zhang–Zhang, SODA 2020, with
   $r=\log^*k$ rounds), while $R_{\varepsilon/k}(\mathrm{EQ}_n)=\Omega(\log(k/\varepsilon))$ for $n\ge\log(k/\varepsilon)$
   (standard small-error equality bound). Any proof of the conjecture must therefore use a quantity
   strictly between $R_\varepsilon(f)$ and $R_{\varepsilon/k}(f)$.

## Details

**Claim 1 (sources read).** Suruga, arXiv:2608.04141v1, §1.1–1.2, Thms. 1–2, Prop. 10, §2 conventions
(relations, worst-case cost, global error, abort convention). Sherstov, arXiv:2611.30432v1, §1, Thm. 1.1
and Prop. 1.2. Mackenzie–Saffidine, arXiv:2411.19003 (STOC 2025), abstract and scope statement. Braverman,
"Interactive information complexity", ECCC TR11-123 abstract ($\mathrm{IC}(f)$ = amortized randomized
communication, per-coordinate). Zero-error $\mathrm{IC}(\mathrm{EQ})=O(1)$ is from Braverman's paper, as
also reported by Brody–Chakrabarti–Kondapally. I checked Suruga's and Sherstov's statements only, not
their full proofs. Both are unrefereed 2026 preprints.

**Claim 2.** Let $\Pi$ solve $f^k$ with per-coordinate error $\le\varepsilon$ on every input. For $i\in[k]$
define $\pi_i$ on input $(x,y)$ as follows. Publicly sample $X_{<i}\sim\mu_X^{\otimes(i-1)}$ and
$Y_{>i}\sim\mu_Y^{\otimes(k-i)}$. Alice privately samples $X_j\sim\mu(\cdot\mid Y_j)$ for $j>i$, and Bob
privately samples $Y_j\sim\mu(\cdot\mid X_j)$ for $j<i$. They run $\Pi$ with $(x,y)$ in coordinate $i$
and output coordinate $i$. The error of $\pi_i$ on $(x,y)$ is an average of $\Pi$'s coordinate-$i$ error
over the other coordinates, so it is at most $\varepsilon$. Let $U_i=(X_{<i},Y_{>i})$. Under
$\mu^{\otimes k}$ we have $I(X_i;Y_{<i}\mid X_{<i}Y_{\ge i})=0$, so
$I(X_i;T\mid Y_iU_i)\le I(X_i;T\mid X_{<i}Y^k)$. Symmetrically,
$I(Y_i;T\mid X_iU_i)\le I(Y_i;T\mid X^kY_{>i})$. Summing over $i$ and applying the chain rule
(forward for Alice, backward for Bob) gives
$\sum_i\mathrm{IC}_\mu(\pi_i)\le\mathrm{IC}_{\mu^k}(\Pi)\le\mathrm{CC}(\Pi)$. So some $i$ has
$\mathrm{IC}_\mu(\pi_i)\le\mathrm{CC}(\Pi)/k$. Maximizing over $\mu$ gives
$R_\varepsilon(f^k)\ge k\max_\mu\mathrm{IC}^\mu_\varepsilon(f)$. A global-error protocol has per-coordinate error
$\le\varepsilon$. (Braverman's minimax relates $\max_\mu\mathrm{IC}^\mu_\varepsilon$ to the prior-free
$\mathrm{IC}_{\varepsilon'}$ up to constants and an error change, so the hypothesis can be stated either way.)

**Claim 3.** If $R_\varepsilon(f^k)\ge ck\,R_\varepsilon(f)$ for all $k$, divide by $k$ and take
$\limsup_k$. Suruga's Prop. 10 gives $cR_\varepsilon(f)\le\mathrm{IC}_0(f)$. Prop. 10 takes a zero-error
$\pi$ with $\mathrm{IC}_{\max}(\pi)\le\mathrm{IC}_0+\eta$ and simulates $\pi^{\otimes m^3}$ within total
variation $\varepsilon$ on every input, at cost $m^3(1+\delta)\mathrm{IC}_{\max}(\pi)$. Since
$\pi^{\otimes m^3}$ is zero-error, the simulation has global error $\le\varepsilon$; padding handles other
lengths. Two ingredients are standard: the simulation (Braverman–Rao / Braverman), and subadditivity of
the information of independent parallel copies under correlated inputs. For the latter, I checked that
$I(X_i;T_i\mid Y_i,Y_{-i},T_{<i})\le\max_\nu\mathrm{IC}_\nu(\pi)$, because $T_i\perp(Y_{-i},T_{<i})$
given $(X_i,Y_i)$. I did not re-verify the simulation lemma, hence [sketch].

**Claim 4(a).** The protocol has $t=9$ rounds, all from Alice to Bob. In each round, public coins pick a
uniform 2-colouring of $[n]$ and, inside each colour class, a uniform random subset. Alice sends the
parity of $x$ on each of the two subsets (2 bits). Bob rejects if both parities differ from his own. He
announces accept/reject (1 bit), 19 bits in total.

If $w=|x\oplus y|\le1$, at most one class contains a differing coordinate. A class with no difference
never shows a parity mismatch, so the protocol never rejects.

If $w\ge2$, both classes contain a difference with probability $1-2^{1-w}\ge1/2$. Given that, both
parities mismatch with probability $1/4$. So a round rejects with probability $(1-2^{1-w})/4\ge1/8$, and
the protocol errs with probability $\le(7/8)^9=0.3007<1/3$. (This matches the known
$R(\mathrm{HD}_d)=O(d\log d)$ at $d=1$; the explicit constant is mine.) Finally, $\mathrm{IC}\le\mathrm{CC}$
for this protocol, which is valid on every input.

**Claim 4(b).** *Rectangles.* Consider the 1-graph of $\mathrm{HD}^n_{\le1}$ with loops (closed Hamming
balls of radius 1), and let $A\times B$ be a 1-monochromatic rectangle.
- $|A|=1$ gives $|B|\le n+1$.
- If $|A|=2$, say $A=\{a,b\}$: when $d(a,b)=1$ the only common neighbours are $a,b$. Indeed, $z\ne a,b$
  within distance 1 of both would make $a\oplus b=(a\oplus z)\oplus(b\oplus z)$ of weight 0 or 2. When
  $d(a,b)=2$, they are the two midpoints. When $d(a,b)\ge3$ there are none. So $|B|\le2$.
- If $|A|\ge3$ with distinct $a,b,c$: when $d(a,b)=1$ the common neighbourhood is inside $\{a,b\}$.
  Both of $a,b$ cannot be within 1 of $c$, since $a\oplus b$ would have even weight. When $d(a,b)=2$,
  the two midpoints are at distance 2 from each other. Their common closed neighbourhood is $\{a,b\}$,
  so $c$ is within 1 of at most one of them. Hence $|B|\le1$, and $|A|\le n+1$.

So $\log|A|+\log|B|\le\max(\log_2(n+1),2)=\log_2(n+1)$ for $n\ge3$. The script below checks the
common-neighbourhood sizes exhaustively for $n\le6$.

*Information.* Fix a zero-error protocol and treat the public coins as part of the transcript $t$. Then
$\Pr[t\mid x,y]=a_t(x)b_t(y)$. Let $A_t=\{x:\Pr_\mu(X=x,T=t)>0\}$ and $B_t$ likewise.

Take $x\in A_t$, $y\in B_t$. Then $a_t(x)b_t(y)>0$, so $t$ occurs on $(x,y)$. The output is 1 for
transcript-determined output, because $t$ occurs on some $\mu$-input, which is a 1-input. If Bob outputs
$g(t,y)$ instead, then $g(t,y)=1$, because $y$ occurs with $t$ on a 1-input. Either way zero error forces
$f(x,y)=1$, so $A_t\times B_t$ is 1-monochromatic.

Under $\mu$, $H(X\mid Y)=H(Y\mid X)=\log_2n$, and
$H(X\mid Y,T=t)+H(Y\mid X,T=t)\le\log|A_t|+\log|B_t|\le\log_2(n+1)$. Hence
$\mathrm{IC}_\mu\ge2\log_2n-\log_2(n+1)\ge\log_2n-1$. This bounds $\mathrm{IC}_0\ge\mathrm{IC}_\mu$ for every
zero-error $\pi$.

**Claim 4(c).** Let $\mu(x,y)=2^{-n}n^{-1}\mathbf 1[d(x,y)=1]$. Then
$\Pr[X=x\mid Y=y,T=t]=a_t(x)/(n\bar a_t(y))$ with $\bar a_t(y)=n^{-1}\sum_{x':d(x',y)=1}a_t(x')$, and
symmetrically for $Y$. So $\mathrm{IC}_\mu(\pi)=\mathbb E[Z]$ with
$Z=\log\frac{a_T(X)b_T(Y)}{\bar a_T(Y)\bar b_T(X)}$. Put $W=2^{-Z}$, $S=\{\mathrm{out}(T)=1\}$ and
$p=\Pr[S]\ge1-\delta$. Jensen gives
$\mathbb E[Z\mathbf 1_S]\ge p\log\frac{p}{\mathbb E[W\mathbf 1_S]}$ and
$\mathbb E[Z\mathbf 1_{S^c}]\ge(1-p)\log\frac{1-p}{\mathbb E[W\mathbf 1_{S^c}]}$.

Now drop the restriction to $a_t(x)b_t(y)>0$, which only increases the sums:
$$\mathbb E[W\mathbf 1_S]\le\sum_{t:\mathrm{out}=1}\mathbb E_{(x,y)\sim\mu}\big[\bar a_t(y)\bar b_t(x)\big]
=\Pr_{\text{walk}}[\pi\text{ outputs 1 on }(X',Y')]\le\rho_n+\delta .$$
Here $X'$ is a uniform distance-1 neighbour of $Y$ and $Y'$ a uniform distance-1 neighbour of $X$. Then
$X'\oplus Y'=e_i\oplus e_a\oplus e_b$, so $\rho_n=\Pr[\mathrm{wt}\le1]=1-\frac{(n-1)(n-2)}{n^2}=\frac{3n-2}{n^2}$,
which the script confirms for $n\le8$. Also $\mathbb E[W\mathbf 1_{S^c}]\le1$, so
$\mathbb E[Z\mathbf 1_{S^c}]\ge(1-p)\log(1-p)\ge-1/(e\ln2)$.

When the claimed bound is nontrivial we have $1-\delta\ge\rho_n+\delta$, and then $p\log(p/c)$ is
increasing on $[1-\delta,1]$. This gives the stated bound. For example, $\delta\le1/n$ gives
$\mathrm{IC}_\mu\ge\log_2n-O(1)$. This is the $k=m=1$ case of the walk argument in
`2026-12-12-codex-new-r1-g.md` (Claim 1). I re-derived that case independently in this simpler form,
which checks its core Jensen/closing-walk step; the general-$k$ predictor/KL step there remains unchecked.

**Claim 5.** Sherstov's Thm. 1.1 gives $R_\varepsilon(F^k)\ge\mathrm{IC}_\varepsilon(F^k)\ge ck\,\mathrm{IC}_{\varepsilon/k}(F)$.
With $\delta=\varepsilon/k$, Claim 4(c) (minus one bit for the output convention) gives
$\mathrm{IC}_{\varepsilon/k}(\mathrm{HD}^n_{\le1})\ge\log_2\min(n/3,k/\varepsilon)-O(1)$. Independently, Suruga's
lower bound combined with Claim 4(b) gives $\liminf_k\ge(1-\varepsilon)(\log_2n-1)$. The codex walk bound
(refined form) gives $k(\log L-\log\log L-O(1))$ with $L=\min(k,n/3)$. All three routes are unrefereed or
unverified, hence [sketch]. The per-coordinate amortized cost is $\mathrm{IC}_\varepsilon\le19$, so the
global-error and per-coordinate amortized costs of a total Boolean function differ by an unbounded
factor. The direct sum *conjecture* itself holds for $\mathrm{HD}_{\le1}$: the global-error cost of $k$
copies is $\Omega(k)$, since the $k$ output bits take all $2^k$ values for a fixed Bob input. This is no
counterexample.

**Claim 6.** Immediate from Claim 4(a),(b) at $k=1$.

**Claim 7.** This is the upper bound of Huang–Pettie–Zhang–Zhang with constant failure probability and
$r=\log^*k$ rounds, cost $O(k)$. The lower bound $R_\delta(\mathrm{EQ}_n)=\Omega(\log(1/\delta))$ for
$n\ge\log(1/\delta)$ is standard. It is folklore and was also observed in Claim 3 of the codex attempt for
a quadratic test.

## Verification

- `attempts/randomized-communication-direct-sum/hd1_checks.py` (pure Python 3, exact `Fraction`
  arithmetic, under 1 s) checks:
  - the common-neighbourhood sizes $n+1,2,1$ for $|A|=1,2,3$, exhaustively for $n=1..6$;
  - $\rho_n=(3n-2)/n^2$ exactly for $n=2..8$;
  - the per-round rejection probability $(1-2^{1-w})/4$ for $w=2..10$, its minimum $1/8$, and the error
    bound $(7/8)^9\approx0.3007<1/3$.

  It establishes only these finite facts. The general-$n$ statements are proved analytically above.
- No Lean: this problem has `lean_status: pending` and no frozen statement. The Core library has no
  protocol or information-cost definitions, so a formal version of Claims 2–4 would require first
  building that infrastructure.
- Not independently reviewed.

## Dead ends

- **Direct resolution.** A disproof needs a total $f$ with $R_\varepsilon(f)\gg\mathrm{IC}_0(f)$ (Claim 3),
  which is strictly harder than $R\gg\mathrm{IC}_\varepsilon$. The known Ganor–Kol–Raz / Rao–Sinha separations
  are for relations or partial functions. I found no route to totalize them: any total extension must
  handle off-promise inputs at zero information, and the codex attempt's planted-lift dead end covers
  the natural certificate approach. A proof needs $R_\varepsilon(f)\le C\,\mathrm{IC}_{\varepsilon/k}(f)$ in the
  regime where it is used. For bounded $k$ that is the general compression problem
  $R=O(\mathrm{IC}_\varepsilon)$, open since BBCR. The best general tools are $\tilde O(\sqrt{\mathrm{IC}\cdot C})$
  and $2^{O(\mathrm{IC})}$. Product-distribution compression ($O(\mathrm{IC}\log^2\mathrm{IC})$, Sherstov 2018)
  does not apply to worst-case $R_\varepsilon$ of general total $f$.
- **Finite-$k$ $\mathrm{IC}_0$ route.** Hoping to prove $R_\varepsilon(f^k)\ge ck\,\mathrm{IC}_0(f)$ at every $k$ and
  then aim at $R=O(\mathrm{IC}_0)$ fails by Claim 6. The obstruction is exact: $\mathrm{IC}_0$ is only the
  $k\to\infty$ rate.

## References

- Prior attempt: `2026-12-12-codex-new-r1-g.md`. Claim 4(c) independently re-derives its walk bound at
  $k=m=1$; Claim 5 is consistent with its Claim 1 refined form.
- M. Braverman, "Interactive information complexity," STOC 2012; SIAM J. Comput. 44(6), 2015 (ECCC
  TR11-123).
- M. Braverman and A. Rao, "Information equals amortized communication," IEEE Trans. Inf. Theory 60(10),
  2014.
- B. Barak, M. Braverman, X. Chen, A. Rao, "How to compress interactive communication," SIAM J. Comput.
  42(3), 2013.
- A. Ganor, G. Kol, R. Raz, "Exponential separation of information and communication," FOCS 2014; and
  "... for Boolean functions," STOC 2015 / J. ACM 2016 (partial functions).
- D. Suruga, "Zero-error information equals amortized communication complexity," arXiv:2608.04141v1
  (Aug. 2026), Thms. 1–2, Prop. 10, §1.2 ("it remains an open question whether any total function
  exhibits such a separation").
- A. A. Sherstov, "Optimal XOR lemmas for information complexity," arXiv:2611.30432v1 (Nov. 2026),
  Thm. 1.1.
- S. Mackenzie and A. Saffidine, "Refuting the direct sum conjecture for total functions in deterministic
  communication complexity," STOC 2025, pp. 572–583 (arXiv:2411.19003).
- E. Blais and J. Brody, "Optimal separation and strong direct sum for randomized query complexity,"
  CCC 2019.
- D. Huang, S. Pettie, Y. Zhang, Z. Zhang, "The communication complexity of set intersection and multiple
  equality testing," SODA 2020 (arXiv:1908.11825).
- A. A. Sherstov, "Compressing interactive communication under product distributions," SIAM J. Comput.
  47(2), 2018.
- Novelty check: searches "direct sum randomized communication complexity total functions information
  complexity separation 2026" and "Mackenzie Saffidine refuting direct sum", plus reading the Suruga and
  Sherstov introductions.
  - The global- vs per-coordinate distinction and the $\mathrm{IC}_0$ characterization are Suruga's.
  - The sandwich (Claims 2–3) is a direct combination of known results.
  - The $\mathrm{HD}_{\le1}$ bounds (Claim 4) are elementary. Small-error information bounds for Hamming
    distance (Blais–Brody–Ghazi, RANDOM 2014) are related, so I make no priority claim.
  - What is new here is the explicit observation that the problem file's amortization identity fails
    in its own model, with an explicit total Boolean witness.
