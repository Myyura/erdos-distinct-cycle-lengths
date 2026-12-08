# The asymptotic constant in Erdős’s problem on distinct cycle lengths

Zhe Zhang, Zekun Wang and Renwen Tian. These authors contributed equally to this work. [Paper on arXiv](https://arxiv.org/abs/2611.39523)

For an $n$-vertex simple graph with pairwise distinct cycle lengths, let $f_s(n)$ be the maximum number of edges. The paper proves that $(f_s(n)-n)/\sqrt n$ converges to a constant $C$ with $1.5752<C<1.5766$.

| Result | Proofs and checks |
| --- | --- |
| Theorems 1.1–1.3. The limit, the prescribed-order bounds on $f_s(n)$, and the packing and price characterizations of $C^2$. | [Lean declarations](lean/DistinctCycleLengths/CurrentPaper.lean) · [Theorem index and build instructions](lean/) |
| Section 5. A packing on five graphs excludes the value conjectured by Lai and Liu. | [Nine-row table](verification/inputs/five-graph-table.json) · [Exact check](verification/verify_five_graphs.py) |
| Proposition 7.1. The packing lower bound $C>1.575237$. | [Appendix A witness and rational replay](verification/certificates/packing/) · [Lean deduction and fixed-layer hypothesis](lean/README.md#numerical-interval) |
| Corollary 7.2. The two-state upper bound $C<1.57659245849$. | [Price integral and finite kernel checks](verification/certificates/two-state/) · [Lean deduction and off-catalogue hypothesis](lean/README.md#numerical-interval) |

From this directory, run the following with Python 3.10 or later to check the five-graph table and both numerical bounds.

```sh
python3 -I -S -B verification/verify_numerics.py
```

[Verification instructions and inputs](verification/) · [Numerical output](verification/results/numerics.txt) · [Lean axiom audit](verification/results/lean-audit.txt)
