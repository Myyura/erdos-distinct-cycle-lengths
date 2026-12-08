# Lean verification for arXiv v2

The formal statements use the extremal function $f_s(n)$ and the graph coefficient $C$ of the revised manuscript. For Theorems 1.1–1.3, start with `DistinctCycleLengths.CurrentPaper.theorem_1_1`, `theorem_1_2` and `theorem_1_3`. The index follows the numbering in v2. [Main declarations](DistinctCycleLengths/CurrentPaper.lean) · [Full v2 theorem index](REVISED.md)

The nine-row packing in Section 5 has a Lean proof. For Proposition 7.1 the numerical deduction uses the fixed-layer density bounds of a separate packing witness. For Corollary 7.2 Lean checks the finite catalogue and takes the cycle-weight theorem for the remaining irreducible kernels as a hypothesis. The supplementary material accompanying v2 gives the mathematical arguments, and the verification directory includes the Appendix A and B computations. [Numerical theorem statements and hypotheses](REVISED.md#numerical-interval) · [Verification scripts](../verification/)

## Reproduce the verification

From this directory, with elan, Git and Python 3 installed, run the following on macOS or Linux to compile the dependencies of Theorems 1.1–1.3 and print their transitive axioms.

```sh
lake exe cache get $(python3 ../verification/check_lean.py --main-theorems --imports)
lake env python3 ../verification/check_lean.py --main-theorems
```

For the complete numerical replay and Lean audit, run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

The checker compiles proof modules serially and enforces a 2,800 MiB resident-memory limit on each Lean process. The v2 audit covers 481 declarations and records their transitive axioms and the digest of 8,049 proof sources. [v2 audit record](../verification/results/revised-lean-audit.txt) · [Verifier](../verification/check_lean.py) · [Third-party proof sources](THIRD_PARTY.md)

## arXiv v1

The archived index follows the four main theorems and the numbering in the first version. [v1 theorem index](V1.md) · [v1 on arXiv](https://arxiv.org/abs/2611.39523v1)
