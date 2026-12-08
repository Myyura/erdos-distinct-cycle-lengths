# The asymptotic constant in Erdős’s problem on distinct cycle lengths

Zhe Zhang, Zekun Wang and Renwen Tian. These authors contributed equally to this work.

## Verification for the arXiv v2 manuscript

The Lean project and verification scripts accompany the manuscript with the prescribed-order big-O estimate and the interval $1.5752<C<1.5766$. [Paper on arXiv](https://arxiv.org/abs/2611.39523) [Theorem index by v2 number](lean/REVISED.md) · [Lean build instructions](lean/) · [Numerical verification and inputs](verification/)

| Result in v2 | Where to check it |
| --- | --- |
| Theorems 1.1–1.3. The limit, bounds on $f_s(n)$ and the packing and price characterizations of $C^2$. | [Three main theorems in Lean](lean/DistinctCycleLengths/CurrentPaper.lean) · [Source build and axiom audit](verification/README.md#rebuilding-the-lean-proofs) |
| Section 5. The nine-row packing on five graphs excludes the Lai–Liu value. | [Lean proof](lean/DistinctCycleLengths/V2FiveGraph.lean) · [Five-graph table data](verification/inputs/five-graph-table.json) · [Exact check](verification/verify_five_graphs.py) |
| Proposition 7.1. The printed lower bound is $C>1.575237$. | [Appendix A packing replay, 964 fixed rows](verification/verify_rescaled_lower.py) · [Lean deduction and its fixed-layer hypothesis, 969 fixed rows](lean/REVISED.md#numerical-interval) |
| Corollary 7.2. The two-state price gives $C<1.57659245849$. | [Appendix B price integral](verification/verify_trapezoid_upper.py) · [Lean catalogue check and off-catalogue hypothesis](lean/REVISED.md#numerical-interval) |

From this directory, run the following with Python 3.10 or later to reproduce the five-graph table and both numerical bounds.

```sh
python3 -I -S -B verification/verify_numerics.py
```

The verification guide also gives the separate checks for Appendix C. [Numerical output](verification/results/revised-numerics.txt) · [Lean audit record](verification/results/revised-lean-audit.txt)

## arXiv v1

The first version uses an 18-row packing certificate and its own theorem numbering. [v1 on arXiv](https://arxiv.org/abs/2611.39523v1) · [v1 theorem index](lean/V1.md) · [v1 packing certificate](verification/v1/)
