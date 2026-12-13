---
problem: discrete-entropy-power-inequality
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The frozen statement already has a by-hand route: Liu's preprint or the preprint-free chain, plus truncation. This attempt asks a sharper question about the tolerance $\varepsilon$: **for which orders $n$ is it actually needed at high entropy, and how large is the optimal tolerance?**

1. The known witness for the necessity of $\varepsilon$ at $n=1$ is the centred discrete Gaussian, by the exact theta identity in Claim 5(b) of `2026-12-06-gemini-4-neon-single-exponential-rate.md`. That witness does **not** extend to higher orders. For every $n\ge2$, discrete Gaussians satisfy the $\varepsilon$-free inequality $\delta_n>b_n$ at all large variances. The surplus has an explicit leading term (Claim 1, `[sketch]`), which agrees with 60–120-digit computation to relative error below $2\cdot10^{-6}$ for $v\in[1.5,3]$.
2. A constrained search over all laws on up to 31 consecutive integers gives empirical thresholds for $n=2,3,4,5$: about $0.651$, $0.489$, $0.40$ and $0.34$ nats. Above them, no violation of the $\varepsilon$-free inequality $H(S_{n+1})\ge H(S_n)+b_n$ was found. Below them violations exist, and the minimisers are three-point near-Gaussian laws.
3. For $n=1$ the worst deficit found at entropy $h$ approaches the discrete-Gaussian deficit. The ratio falls from $1.10$ at $h=0.9$ to $1.0000$ at $h=1.5$. This supports the conjecture that the optimal $n=1$ tolerance is doubly exponentially small, about $4\exp(-\pi e^{2h-1})$. The best proved upper bound is the single-exponential $O((1+h)e^{-2h})$ of `2026-12-11-codex-serial-r1.md`, Claim 1.

None of this settles the frozen statement beyond what earlier attempts record. It sharpens the open "sharp deficit" question, recorded as open in the Dead ends of `2026-12-11-codex-serial-r1.md` and in follow-up item 1 of the gemini file, into two concrete conjectures (Claim 4).

## Approach

I read the problem file, the frozen Lean statement and all twelve earlier attempts. The fixed-order statement has a hand proof: Liu Theorem 1.2 plus the truncation in `2026-12-02-codex-scheduled.md`, or the preprint-free chain in `2026-12-06-claude-opus-5-5-preprint-free-chain.md`. A Lean resolution is blocked by formalizing Tao's inverse theorem and the Tao–Vu inclusions (`2026-12-06-gemini-4-neon-audit.md`), which is far outside a 90-minute budget. Earlier attempts left the optimal rate of the tolerance open. On the lower-bound side only the $n=1$ discrete-Gaussian identity was known. I therefore studied the lower-bound side at every order:

* exact and asymptotic increments of discrete Gaussians at orders $1$–$4$;
* worst-case increments at fixed input entropy, by a penalty-method search with gradients;
* structured candidates $X=mG+B$ (a coarse Gaussian plus a residue pattern) aimed at orders $n\ge2$.

## Claims

Notation: nats; $S_k=X_1+\dots+X_k$ i.i.d.; $\delta_n=H(S_{n+1})-H(S_n)$; $b_n=\tfrac12\ln\frac{n+1}{n}$. $G_v$ is the centred discrete Gaussian with weights $e^{-k^2/(2v)}$. Put $q=e^{-2\pi^2v}$ and $r_k=e^{-4\pi^2v(k-1)/k}$. Define the normalised excess $E_k=H(S_k)-\tfrac12\ln(2\pi e\,k\operatorname{Var}X)$.

1. **[sketch]** *(Discrete Gaussians at every order.)* For $X\sim G_v$, as $v\to\infty$,
   $$E_1=2q(1+o(1)),\qquad E_2=-2q(1+o(1)),\qquad E_k=-k^2r_k(1+o(1))\ (k\ge3).$$
   Consequently
   $$\delta_1-b_1=-4q(1+o(1)),\qquad \delta_2-b_2=2q(1+o(1)),\qquad \delta_n-b_n=n^2r_n(1+o(1))>0\ (n\ge3).$$
   Hence for every $n\ge2$ there is $v_n$ with $\delta_n>b_n$ for all $v\ge v_n$. The family that shows $\varepsilon$ is necessary at $n=1$ does not show it at any $n\ge2$. The table below shows that the shift $c$ in $e^{-(k-c)^2/(2v)}$ changes only the $n=1$ term.
2. **[proved, numerical]** Exact high-precision values (60 and 120 digits, direct convolution, Gaussian tails below $10^{-190}$) of $(\delta_n-b_n)/\text{prediction}$, where the prediction is $-4q$, $2q-9r_3$, $9r_3-16r_4$, $16r_4-25r_5$ for $n=1,2,3,4$:

   | $v$ | $H(X)$ | $n=1$ | $n=2$ | $n=3$ | $n=4$ |
   |---|---|---|---|---|---|
   | 1.0 | 1.4189 | 0.99999999 | 0.99999128 | 1.0014727 | 1.0003386 |
   | 1.5 | 1.6217 | 1.0 | 0.99999999 | 1.0000524 | 1.0000021 |
   | 2.0 | 1.7655 | 1.0 | 1.0 | 1.0000019 | 1.0 |
   | 2.5 | — | 1.0 | 1.0 | 1.0000001 | 1.0 |
   | 3.0 | — | 1.0 | 1.0 | 1.0 | 1.0 |

   This is a finite computation at the listed $v$ only. It does not prove Claim 1 for all large $v$.
3. **[heuristic]** *(Empirical thresholds and extremisers; numerical-evidence type.)* A penalty search over PMFs on $N\le31$ consecutive integers minimised $\delta_n-b_n$ at input entropy $h$. It found violations ($\delta_n<b_n$) only for $h<M_n^{\rm emp}$:

   | $n$ | last violation found | first $h$ with none found | minimiser near threshold |
   |---|---|---|---|
   | 2 | $h=0.650$: $-5.84\cdot10^{-5}$ | $0.652$ | $\approx[0.10,0.79,0.10]$ |
   | 3 | $0.480$: $-4.54\cdot10^{-4}$ | $0.490$ | $[0.068,0.865,0.068]$ |
   | 4 | $0.390$: $-4.44\cdot10^{-4}$ | $0.400$ | $[0.051,0.898,0.051]$ |
   | 5 | $0.330$: $-4.83\cdot10^{-4}$ | $0.360$ | $[0.044,0.912,0.044]$ |

   Above these values the minimum stayed positive at every tested $h$, up to $1.5$ for $n=2$ and up to $1.2$ for $n=3$. The minimisers were near-Gaussian, with minimum surplus between $0.26$ and $1.0$ times the Gaussian surplus at the same entropy.

   For $n=1$, the worst deficit found divided by the discrete-Gaussian deficit at equal entropy was:

   | $h$ | 0.6 | 0.8 | 0.9 | 1.0 | 1.1 | 1.2 | 1.3 | 1.4 | 1.5 |
   |---|---|---|---|---|---|---|---|---|---|
   | ratio | 1.046 | 1.082 | 1.098 | 1.081 | 1.042 | 1.015 | 1.0036 | 1.0006 | 1.0000 |

   The worst deficit at $h=1.5$ is $3.316\cdot10^{-10}$. So the discrete Gaussian is not the exact extremiser at moderate entropy, but it appears to be asymptotically extremal.
4. **[conjectural]**
   (a) For every $n\ge2$ there is an absolute $M_n<\infty$, apparently below $0.66$, such that $\delta_n\ge b_n$ holds with $\varepsilon=0$ whenever $H(X_1)\ge M_n$.
   (b) For $n=1$ the optimal tolerance $\varepsilon_1(M)=\sup_{H(X)\ge M}(b_1-\delta_1)_+$ satisfies $\varepsilon_1(M)=4\exp(-\pi e^{2M-1})(1+o(1))$. In particular it is doubly exponentially small, against the proved single-exponential $O((1+M)e^{-2M})$.
5. **[heuristic]** *(Why $n\ge2$ differs.)* Write $S_k$'s PMF as a sampled Gaussian times a periodic aliasing factor $1+a_k(m)$. Entropy loses about $\tfrac12\mathbb E a_k^2$. The dominant aliases of $S_k$ sit at frequencies $\pm1/k$ and decay as $k$ grows, so the loss decreases with $k$ and $\delta_n-b_n=E_{n+1}-E_n>0$. Only the input itself can carry a lattice bonus $E_1>0$; for the discrete Gaussian, $E_1=+2q$. That bonus is spent at the first step. The same "noise lowers entropy and decays with order" mechanism gives positive surpluses for the random sparse laws of `2026-12-03-codex-attack-discrete-epi.md` and `2026-12-04-codex-scheduled.md` (where $\delta_n\to b_n$ for $n\ge k$), and for all staircase laws tested in the Dead ends section.

## Details

**Derivation sketch for Claim 1.** By Poisson summation, the characteristic function of $G_v$ on $\mathbb R/\mathbb Z$ is $\varphi(\xi)\propto\sum_{l}g(\xi-l)$, where $g(\xi)=e^{-2\pi^2v\xi^2}$.

* $E_1$. The theta expansion gives $H(X)=\tfrac12\ln(2\pi ev)+q(2-4\pi^2v)+O(v^2q^2)$ and $\operatorname{Var}X=v-8\pi^2v^2q+O(v^3q^2)$. Hence $E_1=2q+O(v^2q^2)$.
* $E_2$. The exact identity $\delta_1=\tfrac12h_2(w_v)$, $w_v=\theta_3^2/(\theta_3^2+\theta_2^2)$ (gemini Claim 5(b)), gives $\delta_1=b_1-4q(1+O(q))$. Hence $E_2=E_1-4q$.
* $E_k$ for $k\ge3$. Expand $\varphi^k=(\sum_l g(\xi-l))^k$. The cross terms $k\,g(\xi)^{k-1}g(\xi\mp1)$ equal $k\,e^{-2\pi^2vk(\xi\mp1/k)^2}e^{-2\pi^2v(k-1)/k}$. They are Gaussians with the same curvature as the main term $g^k$, recentred at $\pm1/k$. After inversion they multiply the sampled Gaussian of variance $kv$ by $1+a_k(m)$, with $a_k(m)=2k\,e^{-2\pi^2v(k-1)/k}\cos(2\pi m/k)$. Expanding $-\sum p(1+a)\ln(p(1+a))$ to second order loses $\tfrac12\mathbb E[a_k^2]=k^2r_k$. The first-order term vanishes because the cosine averages to zero against the slowly varying Gaussian, up to $O(q)$. All other cross terms are smaller by a factor $e^{-c v}$. Since $\mathbb E S_k^2=k\operatorname{Var}X$ exactly, $E_k=-k^2r_k(1+o(1))$.
* For $k=2$ the two alias points $\pm\tfrac12$ coincide, so $a_2=2e^{-\pi^2v}(-1)^m$ and the loss is $2q$, consistent with the exact identity.

The uncontrolled step is the uniform error bound in the second-order entropy expansion. It needs $\sup_m|a_k(m)|\to0$, which holds, plus tail control, which is routine for Gaussians. That gap makes this a `[sketch]`.

**Search method (Claim 3).** Set $p=\operatorname{softmax}(\theta)$ on $\{0,\dots,N-1\}$. Minimise $\delta_n(p)-b_n+\mu(H(p)-h)^2$ with $\mu=10^5$, using L-BFGS-B with exact gradients. The gradient of $H(p^{*k})$ is $k\,(L_k\star p^{*(k-1)})$, where $L_k=-\ln p^{*k}-1$ and $\star$ is correlation. Starts: discrete Gaussians with shift $0$, $1/4$ or $1/2$ at matched entropy, then perturbed; random Dirichlet windows; sparse random vectors; perturbations of the incumbent best. Points with $|H(p)-h|>2\cdot10^{-3}$ were discarded. Each reported value was compared with the centred discrete Gaussian at the same achieved entropy. Arithmetic is float64, so values below about $10^{-11}$ are not resolved; this is why the search stops at $h=1.5$.

**Reproduction.** All scripts are in `attempts/discrete-entropy-power-inequality/code/`:

```
python3 dg_higher_order.py                      # Claim 1 table incl. shifts c (needs mpmath)
python3 dg_asymptotics_check.py 60 1 1.5 2 2.5  # Claim 2 (needs mpmath)
python3 dg_asymptotics_check.py 120 2 2.5 3
python3 gaussian_at_entropy.py 0.8 1.0 1.2 1.4  # Gaussian increments at given entropy
python3 worst_deficit_penalty.py 1 31 11 80 0.6 0.9 1.1 1.4 1.5
python3 worst_deficit_penalty.py 1 21 7 40 0.8 1.0 1.2 1.3
python3 worst_deficit_penalty.py 2 25 13 60 0.65 0.652 0.655 0.658
python3 worst_deficit_penalty.py 2 31 11 80 0.66 0.68 0.70 0.75 1.2 1.4 1.5
python3 worst_deficit_penalty.py 3 25 13 60 0.46 0.47 0.48 0.49
python3 worst_deficit_penalty.py 3 25 11 60 0.3 0.4 0.45 0.5 0.55 0.6 0.8 1.0 1.2
python3 worst_deficit_penalty.py 4 25 13 60 0.33 0.35 0.37 0.39
python3 worst_deficit_penalty.py 4 21 13 40 0.40 0.41 0.6 1.0
python3 worst_deficit_penalty.py 5 17 13 30 0.30 0.33 0.36 0.6
python3 staircase_gaussian.py 2 0,1 0.5 1 2 4 8 16 32 64
```

Arguments of `worst_deficit_penalty.py`: order $n$, support size $N$, RNG seed, number of starts, then target entropies.

## Verification

* The $n=1$ column of Claim 2 independently confirms gemini's Claim 5(b) asymptotics. The shifted rows from `dg_higher_order.py` give $\delta_1-b_1=0$ at $c=1/2$, also matching gemini's half-shifted identity. At $c=1/3$ and $c=1/4$ the $n=1$ deficit is smaller; the $n\ge2$ values are unchanged to 4–5 digits.
* The search code reproduces the Gaussian values exactly when started there. Where the search beats the Gaussian, the improving laws are listed in the run output.
* No Lean file was produced. The only fully rigorous items are the finite high-precision evaluations, which are reproducible but not interval-certified. A Lean or interval certificate of $\delta_2>b_2$ at one fixed $v$ would be easy follow-up work, but it would not touch the conjecture.

## Dead ends

* **Fractional convolution roots.** The idea was to take $X$ with $S_n$ exactly a discrete Gaussian, i.e. a coefficient sequence of $\vartheta^{1/n}$, and so move the $n=1$ lattice bonus to order $n$. This fails. $\vartheta(\xi)$ has complex zeros on $\operatorname{Re}\xi=\tfrac12$ by the Jacobi triple product. So $\vartheta^{1/n}$ has branch points, and its Fourier coefficients decay only exponentially with alternating sign. They become negative in the tails where the Gaussian main term is smaller. Repairing positivity costs entropy of order $e^{-\pi^2v/4}$, far above the $e^{-2\pi^2v}$ effect being transferred.
* **Staircase / residue laws $X=mG+B$.** These include $m=2$ with $B$ uniform on $\{0,1\}$, $m=3$ with patterns $\{0,1\}$ and $\{0,1,1\}$, $m=4$ with $\{0,1,2\}$, and $m=5$ with $\{0,1\}$. All give $\delta_n-b_n>0$ for $n=1,\dots,4$.
  * When the residue law is not uniform on a coset, $\Delta H(S_k\bmod m)$ contributes an $O(1)$ surplus.
  * For $m=2$ with $B$ uniform, the residue entropy is constant. The first-order carry gains $\mathbb E\operatorname{Var}(C_k\mid R_k)/(2kv)$ are equal ($1/16$ per summand) for $k=2,3,4$. The second-order surplus is still positive: $v^2(\delta_2-b_2)\to+0.0010$ for $v$ from 8 to 64.
* **Product and mixture constructions.** For $X=Y+LG$ with $L$ large, or for mixtures placed on Sidon positions, $\delta_n(X)=\delta_n(Y)+\delta_n(G)$, or the same plus a multinomial-type entropy gain. Both added terms are $\ge0$, so these never produce violations at $n\ge2$.
* **Search limitations.** Supports of at most 31 consecutive integers cannot represent very sparse or very wide laws, and float64 caps $h\le1.5$. Claim 3 is evidence, not proof.

## Novelty check

* I searched the web for discrete Gaussian / theta-function failures of the integer EPI and for higher-order monotonicity. I also searched the repository attempts for "discrete Gaussian", "theta" and "counterexample".
* The only prior lower-bound result is gemini's $n=1$ identity, Claim 5(b), which itself cites the classical theta calculation. Its follow-up item 1 mentions an undocumented $n=1$ search.
* The order-$n$ asymptotics, the $n\ge2$ sign reversal for discrete Gaussians, the empirical thresholds and the asymptotic extremality ratios are not in the attempts.
* I did not find them in Gavalakis (arXiv:2210.06624), in the [stability paper arXiv:2509.14021](https://arxiv.org/pdf/2509.14021), or in the [Sperner-theory paper arXiv:1712.00913](https://arxiv.org/pdf/1712.00913). The search was not exhaustive. Leading-order theta asymptotics of this kind are classical in spirit, so I make no priority claim for Claim 1's computation itself.

## Status of the problem after this attempt

* The frozen statement keeps its earlier status: hand proof via Liu or the preprint-free chain, no Lean proof.
* Still open:
  * whether $\varepsilon$ can be removed at high entropy for $n\ge2$ (Claim 4a);
  * the true decay of the $n=1$ tolerance (Claim 4b);
  * a rigorous version of Claim 1, which is routine but unwritten.

## References

* T. Tao, *Combin. Probab. Comput.* 19 (2010); arXiv:0906.4387v5, Thm 1.13 and display (21).
* L. Gavalakis, arXiv:2210.06624 (v2).
* Z. Liu, arXiv:2609.00399v1.
* Earlier attempts in this directory: `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-discrete-epi.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-preprint-free-chain.md`, `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-audit.md`, `2026-12-06-gemini-4-neon-single-exponential-rate.md` (Claim 5(b), follow-up 1), `2026-12-08-codex-scheduled.md`, `2026-12-11-codex-serial-r1.md` (Claim 1).
