# Lean proofs for the asymptotic-constant paper

Lean 4 verifies all 23 numbered theorems, lemmas and corollaries in version 1 of *The asymptotic constant in Erdős’s problem on distinct cycle lengths*. The four main results use the same extremal function and graph supremum. [arXiv:2611.39523v1](https://arxiv.org/abs/2611.39523v1) · [Manuscript (PDF)](../paper/arxiv-v1.pdf) · [Main theorems in Lean](DistinctCycleLengths/PaperRateTheorem.lean)

For a finite connected simple graph $H$ with at least one edge and pairwise distinct cycle lengths, write $r(H)=|E(H)|-|V(H)|+1$. Set $C=\sup_H r(H)/\sqrt{|E(H)|}$ and $d(n)=n+C\sqrt n-f_s(n)$. The proof gives

$$
\lim_{n\to\infty}\frac{f_s(n)-n}{\sqrt n}=C,
\qquad 0<d(n)\quad(n\ge1),
\qquad d(n)=o\!\left(\frac{\sqrt n}{\sqrt{\log n\,\log\log n}}\right).
$$

It also gives $C^2-D_k=\Theta(1/k)$ for the finite rational programs and $\sqrt{2.45}<C\le\sqrt{\mathcal I}<1.6501$. The lower bound uses the 18 rows of the five-graph certificate accompanying the preprint. [Finite programs](DistinctCycleLengths/PaperMeshTheorem.lean) · [Numerical bounds](DistinctCycleLengths/NumericalTheorem.lean) · [Certificate](../verification/v1/)

For the revised manuscript, see the [theorem-by-theorem verification record](REVISED.md).

## Reproduce the verification

From this directory, with elan, Git and Python 3 installed, run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

The first command obtains the pinned mathlib dependencies. The replay checks the arithmetic certificate, compiles all project sources in a fresh temporary build directory, and checks the transitive axioms of the audited declarations. The proof build runs one single-threaded Lean process at a time. On Linux and macOS the verifier samples resident memory every 50 ms and stops the compiler if a sample exceeds 2,800 MiB. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. [Verifier](../verification/check_lean.py) · [Axiom audit](Audit.lean) · [Saved replay log](../verification/results/lean-audit.txt) · [Third-party proof sources](THIRD_PARTY.md)

## Theorem index

The declaration names below are in the namespace `DistinctCycleLengths`. Import `DistinctCycleLengths` to use them. Each row corresponds to the numbering in arXiv v1.

| Paper | Lean declaration and content |
| --- | --- |
| 1.1 | `theorem_1_1` proves convergence along all integer orders to the supremum over finite admissible seeds. [Limit proof](DistinctCycleLengths/SubdivisionPacking.lean) · [Definition of the coefficient](DistinctCycleLengths/Extremal.lean) |
| 1.2 | `theorem_1_2` proves strict positivity of the deficit at every positive order and the prescribed-order error bound for every positive tolerance. [Theorem](DistinctCycleLengths/PaperRateTheorem.lean) · [Strict inequality](DistinctCycleLengths/StrictDeficit.lean) |
| 1.3 | `theorem_1_3` gives both sides of the inverse-linear error and the explicit inequalities for every $k\ge4$. [Theorem](DistinctCycleLengths/PaperMeshTheorem.lean) · [Certified rational approximations](DistinctCycleLengths/ComputableCoefficient.lean) |
| 1.4 | `theorem_1_4` bounds the same graph supremum using the five-graph packing and weighted spanning trees. [Theorem](DistinctCycleLengths/NumericalTheorem.lean) · [Certificate realization](DistinctCycleLengths/CertificateFamily.lean) |
| 2.1 | `lemma_2_1`, `lemma_2_1_realization` and `lemma_2_1_raw_capacity` give the simultaneous copy counts, actual simple subdivisions with distinct cycle lengths, total edge budget, lower limit and raw-capacity criterion. [Statements](DistinctCycleLengths/PaperNumbered.lean) |
| 3.1 | `lemma_3_1` counts cycles and simple paths between each pair of distinct vertices of a cyclic block, including the loop and parallel-edge cases. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Ear count](DistinctCycleLengths/MeshEarCount.lean) |
| 3.2 | `lemma_3_2` proves the seed-efficiency bound and constructs metric blocks meeting the cutoff, capacity and profit bounds. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Cutoff](DistinctCycleLengths/MetricCutoff.lean) |
| 3.3 | `lemma_3_3` constructs feasible LP masses on the length mesh for summable families of arbitrary finite multigraphs, including disconnected inputs. The positive columns have actual rounded samples and an injective, length-preserving cycle map that preserves the binary rank of every subfamily. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Rounding proof](DistinctCycleLengths/PaperCoverageMesh.lean) |
| 4.1 | `lemma_4_1` bounds cycle counts for a marked pair of edges, a single edge and the entire rigid skeleton. For rank $s$ and $a=s-\Delta+1$, the three bounds are $a$, $as/4000$ and $as^2/4000$. [Theorem](DistinctCycleLengths/PaperMeshTheorem.lean) · [Independent edges](DistinctCycleLengths/RigidIndependentPairs.lean) · [Removable edges](DistinctCycleLengths/RigidRemovable.lean) |
| 4.2 | `lemma_4_2` gives the apex deletion and network reduction, including the exact rank loss and the spanning tree on the retained rim. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Retained and omitted labels](DistinctCycleLengths/PaperRigidSpine.lean) |
| 4.3 | `lemma_4_3` gives the balanced partition on original labels with loss constant 256000. Each side keeps the lengths of its surviving cycles. [Theorem](DistinctCycleLengths/PaperMeshTheorem.lean) · [Cycle labels](DistinctCycleLengths/PaperRigidCoverage.lean) |
| 4.4 | `lemma_4_4` bounds the three sums by 8002, 8000 and 1 times the excess number of terminal paths. Every input network has the required rooted expansion. [Theorem](DistinctCycleLengths/PaperRateTheorem.lean) · [Existence](DistinctCycleLengths/RootedExistence.lean) |
| 4.5 | `lemma_4_5` combines the two copies of the tree. Rank, total length and the equal-length cycle injection also hold after independent zero-edge contractions. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Contraction invariants](DistinctCycleLengths/PaperRigidCoverage.lean) |
| 4.6 | `lemma_4_6` extracts a common subsequence for Borel families over arbitrary graph types. Each returned sample is built from original edges. Integrated rank loss tends to zero, cost does not increase, and the station and background tails are uniform on the subsequence. [Theorem](DistinctCycleLengths/PaperStructureTheorem.lean) · [Cycle map](DistinctCycleLengths/StructureRowOpening.lean) · [Recursive construction](DistinctCycleLengths/OpeningAllNetworks.lean) |
| 4.7 | `lemma_4_7` gives the cost-sensitive $K^2$ cutoff on metric blocks of summable total cost. The construction controls rank and cost and preserves the lengths of surviving cycles in each sample. [Theorem](DistinctCycleLengths/PaperMeshTheorem.lean) · [Output family and sample injections](DistinctCycleLengths/PaperCutoffSamples.lean) |
| 4.8 | `lemma_4_8` constructs a graph at the prescribed order. Its loss constant is chosen before $L$. [Theorem](DistinctCycleLengths/PaperMeshTheorem.lean) · [Graph construction](DistinctCycleLengths/RateGraphMatching.lean) |
| 4.9 | `lemma_4_9_general` gives one subsequence and the packet bounds for arbitrary families of input graph types with the original Borel laws. [Theorem](DistinctCycleLengths/PaperCoveragePackets.lean) · [Finite packet splitting](DistinctCycleLengths/StationPacking.lean) |
| 4.10 | `lemma_4_10` advances the exhaustion invariant on nested subsequences of orders and sources. The new tight part retains the old part and satisfies the packing bound on the paired subsequence. [Theorem](DistinctCycleLengths/PaperExhaustionTheorem.lean) · [Inductive step](DistinctCycleLengths/ExhaustionStep.lean) |
| 5.1 | `lemma_5_1` proves $R^2/M\le C^2$ for admissible metric packings of positive cost. [Theorem](DistinctCycleLengths/NumericalTheorem.lean) |
| 5.2 | `lemma_5_2` gives the inverse-length spanning-tree marginals, the cost inequality and the power and exponential bounds, including loops. [Statement](DistinctCycleLengths/PaperNumbered.lean) · [Weighted tree law](DistinctCycleLengths/MetricTransfer.lean) |
| 5.3 | `corollary_5_3_graph` and `corollary_5_3` give the cycle-price inequality for arbitrary finite multigraphs, the exact integral and the upper bound on $C$. [Statements](DistinctCycleLengths/PaperNumbered.lean) · [Integral](DistinctCycleLengths/TreeIntegral.lean) |
| 6.1 | `corollary_6_1` gives the bipartite limit $C/\sqrt2$ along all integer orders. [Theorem](DistinctCycleLengths/BipartiteLimit.lean) |
| 6.2 | `corollary_6_2` gives the nonnegative little-oh error for the minimum number of edges at rank $r$ and the bounded-error equivalence. [Theorem](DistinctCycleLengths/PaperRateTheorem.lean) · [Inversion of rank and order](DistinctCycleLengths/MinimumRate.lean) |
