---
id: delsarte-lp-asymptotic-binary
title: Asymptotic Value of Delsarte's Linear Programming Bound for Binary Codes
summary: Delsarte's linear program gives the best classical upper bounds on how many binary codewords can be kept far apart. Its large-length value is still unknown. Determining it would say exactly how far this method can push the rate–distance tradeoff, which 2026 preprints improved for the first time since 1977.
status: attempted
category: coding-theory
posed_by: Philippe Delsarte; Robert J. McEliece, Eugene R. Rodemich, Howard Rumsey Jr. and Lloyd R. Welch
posed_year: 1977
tags: [coding-theory, linear-programming-bound, delsarte, krawtchouk, rate-distance-tradeoff, mrrw]
lean_status: pending
---

## Statement

For integers $n \ge 1$ and $0 \le k, i \le n$, let
$K_k(i) = \sum_{j=0}^{k} (-1)^j \binom{i}{j}\binom{n-i}{k-j}$ be the binary Krawtchouk polynomial of
degree $k$. For $1 \le d \le n$, the **Delsarte linear program** is
$$\mathrm{LP}(n, d) = \max\Bigl\{ \sum_{i=0}^{n} A_i \;:\; A_0 = 1,\; A_1 = \dots = A_{d-1} = 0,\; A_i \ge 0,\; \sum_{i=0}^{n} A_i K_k(i) \ge 0 \text{ for } k = 0, \dots, n \Bigr\}.$$
The distance distribution of any binary code $C \subseteq \{0,1\}^n$ with minimum Hamming distance at
least $d$ is feasible, so $A_2(n, d) \le \mathrm{LP}(n, d)$, where $A_2(n, d)$ is the largest size of
such a code. For $\delta \in (0, 1/2)$ define the asymptotic LP rate
$$R_{\mathrm{LP}}(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_2 \mathrm{LP}(n, \lceil \delta n \rceil).$$

**Problem.** Determine $R_{\mathrm{LP}}(\delta)$ for $\delta \in (0, 1/2)$. An answer is a proof that the
limit exists together with an explicit formula (or an explicit one-dimensional variational expression)
for $R_{\mathrm{LP}}(\delta)$ valid on the whole interval $(0, 1/2)$.

## Background

Let $R(\delta) = \limsup_n \frac1n \log_2 A_2(n, \lfloor \delta n \rfloor)$ be the optimal asymptotic
rate of binary codes with relative distance $\delta$. Gilbert (1952) and Varshamov (1957) proved
$R(\delta) \ge 1 - H_2(\delta)$. Every classical asymptotic upper bound, including the two
McEliece–Rodemich–Rumsey–Welch (MRRW) bounds of 1977, comes from feasible dual solutions of
Delsarte's linear program, so $R(\delta) \le R_{\mathrm{LP}}(\delta)$ and $R_{\mathrm{LP}}$ is the limit
of what the LP method can prove. The MRRW bounds stood for 49 years until 2026 preprints improved them
at every $\delta$. Whether $R(\delta)$ equals the Gilbert–Varshamov rate is the catalog entry
`gilbert-varshamov-binary`; this entry asks for the exact value of the LP relaxation, a separate and
more concrete target.

**Related questions.** (i) Determine $R(\delta)$ itself; in particular, close the gap between the
2026 upper bound $\kappa_{\mathrm{bin}}(\delta)$ and $1 - H_2(\delta)$. (ii) Decide whether
higher-order semidefinite (Terwilliger-algebra) hierarchies give asymptotic bounds strictly below
$R_{\mathrm{LP}}(\delta)$.

## What is known

- **Lower bound on $R(\delta)$.** $R(\delta) \ge 1 - H_2(\delta)$, achieved by random linear codes
  (Gilbert 1952; Varshamov 1957).
- **MRRW bounds.** McEliece, Rodemich, Rumsey and Welch (1977) derived the first and second LP bounds
  $M_1(\delta)$ and $M_2(\delta)$ from Delsarte's Krawtchouk inequalities, so
  $R_{\mathrm{LP}}(\delta) \le \min\{M_1(\delta), M_2(\delta)\}$. Navon and Samorodnitsky (2009) gave a
  covering-argument proof of these LP bounds.
- **The LP value is strictly above the GV rate.** Samorodnitsky (2001) showed that the asymptotic LP
  optimum is at least the average of $1 - H_2(\delta)$ and $M_1(\delta)$, so the LP method alone cannot
  prove $R(\delta) = 1 - H_2(\delta)$ (see also the catalog entry `gilbert-varshamov-binary`). Barg and
  Jaffe (1998) studied the LP numerically.
- **2026 improvements of MRRW (unrefereed).** In August–September 2026, OpenAI (*Ten Advances in
  Mathematics and Theoretical Computer Science*, Ch. 2) and Alrabiah and Guruswami (arXiv:2608.09347,
  via classical–quantum channels and the pretty good measurement) strictly beat $M_2(\delta)$ on all of
  $(0, 1/2)$, using moving-subspace spectral certificates; Barg (arXiv:2609.01860) unified the two
  arguments. According to the catalog entry `gilbert-varshamov-binary`, Gay, Jeronimo and Liu
  (arXiv:2608.20287, unrefereed) gave a further hierarchy of bounds, and Salmon (arXiv:2609.03736,
  unrefereed) proved $R_{\mathrm{LP}}(\tfrac12 - \tfrac1\pi) = \tfrac12$ and that this hierarchy
  converges to the Delsarte LP value.
- **Pitfalls.** Do not treat MRRW2 (1977) as the current best upper bound; it was superseded in 2026.
  Delsarte's LP bounds all codes, linear or not; bounds specific to linear codes are a different
  question.

## References

- E. N. Gilbert, "A comparison of signalling alphabets," Bell Syst. Tech. J., 1952.
- R. R. Varshamov, "Estimate of the number of signals in error correcting codes," Dokl. Akad. Nauk
  SSSR, 1957.
- R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., and L. R. Welch, "New upper bounds on the rate of a
  code via the Delsarte–MacWilliams inequalities," IEEE Trans. Inf. Theory, 1977.
- A. Samorodnitsky, "On the optimum of Delsarte's linear program," J. Combin. Theory Ser. A, 2001.
- A. Barg and D. B. Jaffe, "Numerical results on the asymptotic rate of binary codes," 1998.
- M. Navon and A. Samorodnitsky, "Linear programming bounds for codes via a covering argument,"
  Discrete Comput. Geom., 2009.
- OpenAI, "Ten Advances in Mathematics and Theoretical Computer Science," manuscript, 2026 (unrefereed).
- O. Alrabiah and V. Guruswami, "Binary code rate bounds via classical–quantum channels,"
  arXiv:2608.09347, 2026.
- A. Barg, "Comments on the recent improvements of the MRRW bounds," arXiv:2609.01860, 2026.
- W. Gay, F. G. Jeronimo, and L. Liu, "The honeycomb framework for code bounds," arXiv:2608.20287, 2026.
- A. Salmon, "The half-rate linear programming bound for binary codes is $\frac12 - \frac1\pi$,"
  arXiv:2609.03736, 2026.
