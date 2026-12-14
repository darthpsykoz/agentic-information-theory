# Sharp Upper Bounds, Explicit Polynomial Growth, and Finite Witnesses for the Graph-Entropy Splitting Deficit of Kneser Graphs

**Plain-language summary:** Körner's graph entropy measures the zero-error source-coding rate of a source whose symbols can be confused according to the non-edges of a graph, and a classical theorem shows that a graph and its complement split the source entropy with zero deficit for every input distribution if and only if the graph is perfect. While the worst-case splitting deficit $\Delta(G)$ is known for odd cycles, triangle-free graphs, and line graphs via Simonyi's identity $\Delta(G) = \log_2\operatorname{imp}(G)$, quantitative bounds on Kneser graphs $\mathrm{KG}(n, k)$ for $k \ge 3$ and $n \ge 3k$ have remained open. We prove that the uniform distribution on $\mathrm{KG}(n, k)$ has exact deficit $\log_2(n / (k\lfloor n/k\rfloor)) < \log_2(3/2)$ bits (vanishing whenever $k \mid n$), yet $\Delta(\mathrm{KG}(n, k))$ diverges as $\min(k, n/k) \to \infty$ via both a joint-$(n, k)$ probabilistic construction using color-class label sharing and an explicit non-probabilistic co-normal power construction. We also nearly halve the universal upper bound along the balanced diagonal $n \in [k^2, k^2 + k]$ from $k$ to $(k+1)/2$, prove a color-class rank-lifting lemma, and certify the first explicit finite Kneser graphs achieving at least one bit of splitting deficit: $\mathrm{KG}(40, 5)$ ($\Delta \ge 1$ bit) and $\mathrm{KG}(41, 6)$ ($2^{\Delta} \ge 41/20$, $\Delta > 1.0356$ bits). *(Draft Note preprint: finite witnesses certified by exact integer/rational arithmetic and Pass-2 independently refereed; analytic theorems awaiting Lean 4 kernel verification.)*

## Files

- [Manuscript PDF](main.pdf)
- [LaTeX source](main.tex) and [BibTeX bibliography](references.bib)
- [Editorial review and verification ledger](REVIEW.md)
- [Generated label map](labels.json)

## Compilation

```sh
cd paper/kneser-graph-splitting-deficit
tectonic -X compile main.tex
```
