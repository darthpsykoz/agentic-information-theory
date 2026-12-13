---
id: zero-error-ternary-adder-mac
title: Zero-Error Sum Capacity of the Ternary Adder Multiple-Access Channel
summary: Two users each send a word over the symbols 0, 1, 2, and the receiver sees only the position-wise sums. What is the best combined rate that still allows perfect decoding? Even the binary version is unsolved; for three symbols little beyond elementary bounds is recorded.
status: attempted
category: zero-error
posed_by: Tadao Kasami and Shu Lin
posed_year: 1976
tags: [zero-error, multiple-access, adder-channel, uniquely-decodable-codes, additive-combinatorics, feedback]
lean_status: pending
---

## Statement

In the two-user **$q$-ary adder multiple-access channel**, encoders send words
$a \in A \subseteq \{0, 1, \dots, q-1\}^n$ and $b \in B \subseteq \{0, 1, \dots, q-1\}^n$, and the
receiver observes the coordinatewise integer sum $a + b \in \{0, 1, \dots, 2q-2\}^n$. The code
pair $(A, B)$ is **uniquely decodable** (zero-error) if $a + b = a' + b'$ with $a, a' \in A$ and
$b, b' \in B$ implies $a = a'$ and $b = b'$; equivalently, $|A + B| = |A| \cdot |B|$. The
zero-error sum capacity is
$$
C_{0}^{(q)} = \sup \left\{ \frac{\log_2 |A| + \log_2 |B|}{n} : n \ge 1,\ (A, B) \text{ uniquely decodable in } \{0, \dots, q-1\}^n \right\}.
$$

**Problem.** Determine $C_0^{(3)}$, the zero-error sum capacity of the ternary adder MAC. An
answer is its exact value with proof; any improvement of the elementary bounds
$2 \le C_0^{(3)} \le \log_2(2 + 2\sqrt{2}) \approx 2.2716$ (see What is known) is partial progress.

## Background

The binary case $q = 2$ is the catalog entry `zero-error-mac-adder`: there, after fifty years,
uniquely decodable pairs reach about $1.32$ bits per use, and only unrefereed 2026 preprints
push the sum-rate upper bound below the vanishing-error value $1.5$. The ternary channel is the next case of the same
additive-combinatorics problem, with more room for both constructions and converses.

**Related questions.** (i) The growth of $C_0^{(q)}$ with $q$. (ii) The exact zero-error
capacity region of the binary adder MAC with noiseless feedback to both encoders. Feedback
enlarges the vanishing-error capacity region of the binary adder MAC beyond sum rate $1.5$ (Cover
and Leung; Willems 1982 showed the Cover–Leung region is the feedback capacity region for this
class of channels; see `mac-with-feedback`). Dueck (1985), Kasami and Lin, and Belov and Konyagin
studied whether feedback closes the zero-error gap. Zero-error feedback rates must not be
compared with the non-feedback ceiling of $1.5$ bits.

## What is known

- **Binary case ($q = 2$, no feedback):** vanishing-error sum capacity $1.5$ bits; best uniquely
  decodable pair of the classical literature $\frac16 \log_2 240 \approx 1.3178$ (Mattas and
  Östergård 2005); upper bounds strictly below $1.5$ in parts of the region by Urbanke and Li
  (1998), Ordentlich and Shayevitz (2016) and Austrin, Kaski, Koivisto and Nederlof (2018). See
  `zero-error-mac-adder` for the current bounds.
- **Ternary vanishing-error sum capacity (upper bound on $C_0^{(3)}$):** the curated source
  quotes $H(U_1 + U_2) = \frac19(2\log_2 9 + 4\log_2(9/2) + 3\log_2 3) \approx 2.1972$ bits for
  independent uniform inputs. This is not the maximum over independent inputs. Our numerical
  optimization (300 random restarts, December 2026) gives the maximum of $H(X_1 + X_2)$ as
  $\log_2(2 + 2\sqrt2) \approx 2.27155$, attained with $X_1$ uniform on $\{0, 2\}$ and
  $X_2 \propto (1, \sqrt2, 1)$. So $C_0^{(3)} \le 2.2716$.
- **Elementary lower bound:** $A = \{0, 1\}$, $B = \{0, 2\}$ at $n = 1$ has four distinct sums,
  so $C_0^{(3)} \ge 2$. At $n = 1$ this is optimal, since $|A + B| \le 5$.
- **Pitfalls.** With feedback, both the ordinary and the zero-error capacity of the binary adder
  MAC increase, so feedback rates must be compared with feedback benchmarks.

## References

- T. Kasami and S. Lin, "Coding for a multiple-access channel," IEEE Trans. Inf. Theory, 1976.
- R. Urbanke and Q. Li, "Zero-error capacity of the binary adder channel," IEEE ISIT, 1998.
- M. Mattas and P. R. J. Östergård, "A new bound for the zero-error capacity region of the
  two-user binary adder channel," IEEE Trans. Inf. Theory, 2005.
- O. Ordentlich and O. Shayevitz, "A VC-dimension-based outer bound on the zero-error capacity
  of the binary adder channel," IEEE ISIT, 2016.
