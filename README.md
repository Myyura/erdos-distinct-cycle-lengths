# Erdős's problem on graphs with distinct cycle lengths

How many edges can a simple graph on $n$ vertices have if no two cycles have the same length? Write $f_s(n)$ for this maximum. This repository collects papers and computational certificates on the problem. Each paper has its own directory with its source and instructions for reproducing its computations.

## Revised manuscript companion

The Lean 4 companion indexes Theorems 1.1–1.3 by their numbers in the revised manuscript, states the remaining hypotheses for the numerical interval in Section 7, and includes the scripts and input data for the two certificates. [Theorem index](https://github.com/Myyura/erdos-distinct-cycle-lengths/blob/lean/revised-paper/asymptotic-constant/lean/REVISED.md) · [Verification scripts and data](https://github.com/Myyura/erdos-distinct-cycle-lengths/tree/lean/revised-paper/asymptotic-constant/verification)

## [The asymptotic constant in Erdős’s problem on distinct cycle lengths](asymptotic-constant/)

Zhe Zhang, Zekun Wang and Renwen Tian determine the leading coefficient of the surplus $f_s(n)-n$ in terms of finite graphs. The preprint is available on arXiv. [arXiv:2611.39523](https://arxiv.org/abs/2611.39523) · [Paper (PDF)](asymptotic-constant/paper.pdf) · [LaTeX source](asymptotic-constant/source/main.tex) · [Five-graph certificate](asymptotic-constant/certificates/)

1. The ratio $(f_s(n)-n)/\sqrt n$ converges to $C$. This constant is the supremum of $r/\sqrt m$ over connected simple graphs with distinct cycle lengths and at least one edge, where $r$ is the cycle rank and $m$ the number of edges.
2. The shortfall $n+C\sqrt n-f_s(n)$ is positive for every $n\ge1$ and is $o\bigl(\sqrt{n/(\log n\,\log\log n)}\bigr)$ as $n$ tends to infinity through all integers.
3. The paper gives finite rational linear programs with mesh $1/k$ whose optimum $D_k$ satisfies $C^2-D_k=\Theta(1/k)$. An explicit error bound lets one choose the mesh for a prescribed accuracy.
4. A packing of five graph types gives $C>\sqrt{2.45}>\sqrt{22}/3$, ruling out the value conjectured by Lai and Liu. A weighted spanning-tree argument gives $C<1.6501$.

The additive question remains open. Is there an absolute constant $K$ such that $f_s(n)\ge n+C\sqrt n-K$ for every sufficiently large $n$?

Lean verifies all 23 numbered results of arXiv v1, including the prescribed-order error and the five-graph numerical bound. [Lean theorem index and replay instructions](asymptotic-constant/lean/)

To verify the five-graph certificate from the repository root, run the following with Python 3.10 or later.

```sh
python3 -I -B asymptotic-constant/certificates/verify_certificate.py
```
