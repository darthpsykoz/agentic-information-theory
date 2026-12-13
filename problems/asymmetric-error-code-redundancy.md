---
id: asymmetric-error-code-redundancy
title: Optimal Size of Binary Codes Correcting a Fixed Number of Asymmetric Errors
summary: On a Z-channel a transmitted one can turn into a zero but never the reverse. How large can a binary code of length n be if it corrects any two such errors? The size is of order 2 to the n over n squared, but the exact constant factor is unknown.
status: attempted
category: coding-theory
posed_by: Rom Varshamov; Torleiv Kløve
posed_year: 1973
tags: [coding-theory, asymmetric-errors, z-channel, varshamov-codes, combinatorial-coding]
lean_status: pending
---

## Statement

For $x, y \in \{0,1\}^n$ let $N(x, y) = |\{i : x_i = 1, y_i = 0\}|$ and define the **asymmetric distance**
$$
d_a(x, y) = \max\{N(x, y), N(y, x)\}.
$$
A code $C \subseteq \{0,1\}^n$ corrects $t$ asymmetric ($1 \to 0$) errors if and only if $d_a(x, y) \ge t + 1$ for all distinct $x, y \in C$. Let
$A_a(n, d)$ be the largest size of a binary code of length $n$ with minimum asymmetric distance at least $d$. For fixed $t \ge 1$ set
$$
\underline c_t = \liminf_{n \to \infty} \frac{2^n}{n^t A_a(n, t+1)}, \qquad \overline c_t = \limsup_{n \to \infty} \frac{2^n}{n^t A_a(n, t+1)} .
$$

**Problem.** For $t = 2$, prove that $\underline c_2 = \overline c_2$ and determine the common value $c_2$, so that
$A_a(n, 3) \sim 2^n / (c_2 n^2)$.

## Background

Asymmetric errors model channels where one transition dominates, such as optical links without spontaneous emission
and some memory technologies. The Z-channel admits codes slightly larger than symmetric ones: single asymmetric errors are
corrected by the Varshamov–Tenengolts and Constantin–Rao codes at every length. In the linear-distance regime the
asymmetric problem reduces to the symmetric one (see Pitfalls), so the distinctive open question is the constant factor at a
fixed number of errors. Already for $t = 2$ the best constructions and the best upper bounds differ by a constant factor.

The binary rate in the linear-distance regime is the catalog entry `gilbert-varshamov-binary`; constant-weight codes, which
give the upper bounds here, are `constant-weight-code-rate`.

**Related questions.**
- The same constant for $t = 1$, where a factor-of-2 gap remains, and for every fixed $t \ge 3$.
- Exact values of $A_a(n, d)$ for moderate lengths, for example $n \le 24$.

## What is known

- **Weight-partition sandwich.** $A_2(n, 2d - 1) \le A_a(n, d) \le \sum_{w=0}^{n} A(n, 2d, w) \le (n+1) \max_w A(n, 2d, w)$, where $A_2$ is the
  unrestricted binary code size and $A(n, 2d, w)$ the constant-weight code size (Borden 1983). Combined with Bassalygo–Elias,
  this settles the linear-distance asymptotic rate: $R_a(\delta) = \max_\omega R_{\mathrm{cw}}(2\delta, \omega) = R(2\delta)$ (source entry).
- **$t = 1$.** Varshamov–Tenengolts and Constantin–Rao codes give $A_a(n, 2) \gtrsim 2^n/(n+1)$, while the elementary upper bound
  of Borden and Varshamov is $2^{n+1}/(n+2) \sim 2 \cdot 2^n/n$, leaving a factor-of-2 gap; refined Kløve bounds narrow it at finite
  lengths (source entry). The source also describes the $t = 1$ codes as beating symmetric Hamming codes by a factor of 2;
  at lengths $n = 2^m - 1$, perfect Hamming codes already have $2^n/(n+1)$ codewords.
- **$t \ge 2$.** Varshamov (1973), Delsarte–Piret (1981), Weber–de Vroedt–Boekee (1988) and Etzion (1991) constructed codes with
  roughly $2^n/(n+1)^t$ codewords; Borden (1983) and Kløve (1981) proved sphere-packing and constant-weight upper bounds
  scaling roughly as $t! \cdot 2^t \cdot 2^n/n^t$ (source entry).
- **Open.** For fixed $t \ge 1$, especially $t = 2$, a constant-factor gap of order $t!\,2^t$ separates the Varshamov and Etzion
  constructions from the Borden–Kløve upper bounds; the exact leading constant $c_t$, and exact optimal sizes $A_a(n, d)$ even for
  $n \le 24$, are open (source entry).
- **Pitfalls.** Do not claim that $R_a(\delta)$ differs asymptotically from $R(2\delta)$: pigeonholing over the Hamming weights
  $w \in \{0, \dots, n\}$ proves $R_a(\delta) = R(2\delta)$. The genuinely open question is the constant-factor law for a fixed number of
  asymmetric errors.

## References

- T. Kløve, "Error correcting codes for the asymmetric channel," Tech. Rep., Univ. Bergen, 1981.
- J. M. Borden, "Optimal asymmetric error correcting codes," Inform. Control, 1983.
- J. H. Weber, C. de Vroedt, and D. E. Boekee, "Bounds and constructions for binary codes of length less than 24 and asymmetric distance less than 6," IEEE Trans. Inf. Theory, 1988.
- T. Etzion, "New lower bounds for asymmetric and unidirectional codes," IEEE Trans. Inf. Theory, 1991.
