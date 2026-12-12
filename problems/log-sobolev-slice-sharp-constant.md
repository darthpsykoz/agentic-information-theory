---
id: log-sobolev-slice-sharp-constant
title: Sharp Modified Log-Sobolev Constant on the Boolean Slice, and Stability of Log-Sobolev Inequalities
summary: Log-Sobolev constants measure how fast random walks forget their start, in the sense of entropy. For the walk that swaps an element in and out of a fixed-size subset, the order of the constant is known but not the sharp constant. A companion question asks how stable the log-Sobolev inequality is.
status: attempted
category: entropy-inequalities
posed_by: folklore, following Lee and Yau
posed_year: 1998
tags: [entropy-inequalities, log-sobolev, markov-chains, functional-inequalities, stability]
lean_status: pending
---

## Statement

Fix integers $1 \le k \le n/2$ and let $\mu$ be the uniform distribution on the **Boolean
slice** $\binom{[n]}{k}$, the $k$-element subsets of $[n] = \{1, \dots, n\}$. For
$S \in \binom{[n]}{k}$, $i \in S$ and $j \notin S$, let $S^{ij} = (S \setminus \{i\}) \cup \{j\}$.
The **swap (Bernoulli–Laplace) Markov chain** moves from $S$ to each $S^{ij}$ at rate
$1/n^2$. Its Dirichlet form is
$$\mathcal{E}(f, g) = \frac{1}{2n^2}\, \mathbb{E}_{S \sim \mu} \sum_{i \in S,\ j \notin S}
\big(f(S^{ij}) - f(S)\big)\big(g(S^{ij}) - g(S)\big).$$
For $f > 0$ write $\mathrm{Ent}_\mu(f) = \mathbb{E}_\mu[f \log f] - \mathbb{E}_\mu[f] \log \mathbb{E}_\mu[f]$.
The **modified log-Sobolev constant** and the **standard log-Sobolev constant** are
$$\rho_0(n,k) = \inf_{f > 0,\ f \ne \text{const}} \frac{\mathcal{E}(f, \log f)}{\mathrm{Ent}_\mu(f)},
\qquad
\rho(n,k) = \inf_{f > 0,\ f \ne \text{const}} \frac{\mathcal{E}(\sqrt f, \sqrt f)}{\mathrm{Ent}_\mu(f)}.$$

**Problem.** Determine $\rho_0(n,k)$ exactly for all $1 \le k \le n/2$, or at least its sharp
leading-order asymptotics: an explicit $\varphi(n,k)$ with
$\rho_0(n,k)/\varphi(n,k) \to 1$ as $n \to \infty$, uniformly in $1 \le k \le n/2$.

## Background

Log-Sobolev inequalities (Gross 1975) control the entropy decay of a Markov semigroup and
are equivalent to hypercontractivity of the semigroup; the modified version controls
exponential decay of relative entropy along the chain. Both give mixing-time bounds,
concentration of measure and strong data-processing constants for the corresponding
noisy channel. The slice and the symmetric group under random transpositions are the
basic non-product examples: the chain conserves the number of ones, so tensorization
arguments that give the sharp hypercube constants do not apply. Sharp-order bounds now
follow from spectral and entropic independence, but the sharp constants are unknown.
See the catalog entries `hypercontractivity-ribbon-discrete` and `log-sobolev-hypercube-sharp`
(which concerns the Fourier entropy–influence conjecture).

**Related questions.** (i) The same problem for the standard constant $\rho(n,k)$, whose
order is known (Lee and Yau 1998), and for the symmetric group $S_n$ under random
transpositions. (ii) **Quantitative stability (deficit):** for $f : \{0,1\}^n \to \mathbb{R}_{\ge 0}$
with $\mathbb{E}[f] = 1$ on the hypercube, or for $f$ on $(\mathbb{R}^n, \gamma)$, find the
sharpest dimension-free lower bound on the deficit $\frac12 \mathcal{E}(f, \log f) - \mathrm{Ent}(f)$
in terms of a distance from $f$ to the nearest tilted (respectively Gaussian) extremizer,
without extra Poincaré or moment hypotheses.

## What is known

- **Order of the standard constant on the slice:** Lee and Yau (1998) proved
  $\rho(n,k) = \Theta\big(1/(n \log(n^2/(k(n-k))))\big)$, up to absolute constants.
- **Modified constant:** Gao and Quastel (2003) and Goel (2004) improved $\rho_0$ on $S_n$
  and on the slice; Bobkov and Tetali (2006) developed modified log-Sobolev inequalities in
  discrete settings.
- **Sharp order via spectral and entropic independence:** Salez (2022), Cryan, Guo and Mousa
  (2021), and Anari, Liu and Oveis Gharan (2021) proved sharp order bounds for matroid bases
  and slices.
- **Stability:** Indrei and Marcon (2014) and Eldan, Lehec and Shenfeld (2020) proved
  stability for the Gaussian log-Sobolev inequality under extra Poincaré or moment
  assumptions, and showed that unconditional quadratic $W_2^2$ stability fails.
- **Open:** the exact leading constant of $\rho_0(n,k)$ on the slice and on $S_n$, and the
  optimal dimension-free stability metric for Boolean-cube and Gaussian log-Sobolev
  inequalities without extra hypotheses.
- **Pitfalls.** Do not confuse the standard constant $\rho$ (Dirichlet form
  $\mathcal{E}(\sqrt f, \sqrt f)$) with the modified constant $\rho_0$
  ($\mathcal{E}(f, \log f)$). On the slice and on $S_n$ they can differ by a $\log n$ factor.
  The rate normalization above (each swap at rate $1/n^2$) is chosen to match the displayed
  Lee–Yau order; other normalizations rescale both constants.

## References

- L. Gross, "Logarithmic Sobolev inequalities," Amer. J. Math., 1975.
- T.-Y. Lee and H.-T. Yau, "Logarithmic Sobolev inequality for some models of random
  walks," Ann. Probab., 1998.
- S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev inequalities in discrete
  settings," J. Theor. Probab., 2006.
- R. Eldan, J. Lehec, and Y. Shenfeld, "Stability of the logarithmic Sobolev inequality via
  the Föllmer process," Ann. Inst. H. Poincaré Probab. Stat., 2020.
