# The Sharp Uniform Asymptotic Modified Log-Sobolev Constant on the Boolean Slice

**Plain-language summary:** The Bernoulli--Laplace (swap) Markov chain repeatedly exchanges a chosen element of a $k$-element subset of $\{1, \dots, n\}$ with an element outside it. Its modified log-Sobolev constant $\rho_0(n, k)$ governs the fastest exponential rate at which relative entropy decays toward the uniform distribution on the Boolean slice, and although its order of magnitude $\Theta(1/n)$ has been known for over two decades, the sharp leading constant had remained open. This paper establishes the sharp uniform asymptotics $n\rho_0(n, k) = c(k/n) + O((\log\log n)/(\log n)^2)$ uniformly across all $1 \le k \le n - 1$, where $c(p) \in [1, 2]$ is the exact modified log-Sobolev constant of a single Bernoulli($p$) coordinate. At half filling this doubles the best previous asymptotic lower bound from $1$ to the optimal value $2$, while in the sparse regime $k/n \to 0$ it pins down the exact first-order correction $1 + 1/\log(n/k)$. The paper also constructs an explicit finite elementary approximant with no continuous optimization and proves via explicit radially symmetric witnesses that $n\rho_0(n, k) < c(k/n)$ strictly for $(n, k) \in \{(4, 2), (5, 2), (6, 3)\}$, showing that single-coordinate extremality is genuinely asymptotic rather than exact at every finite size.

## Files

- `main.tex` — Standalone manuscript (`IEEEtran` single-column draft format).
- `references.bib` — Complete BibTeX bibliography.
- `REVIEW.md` — Peer-review ledger, paper-to-Lean verification map, and primary-source verification log.
- `main.pdf` — Compiled PDF (generated via Tectonic).
