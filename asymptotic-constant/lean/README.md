# Lean formalization of the asymptotic-constant paper

Lean proves the finite-graph formula for the limit and both numerical bounds in the [submitted paper](../paper.pdf). With $a_n=(f_s(n)-n)/\sqrt n$, the checked statements include

$$\lim_{n\to\infty}a_n=C=\sup_H r(H)/\sqrt{m(H)},\qquad \sqrt{2.45}<C\le\sqrt{\mathcal I}<1.6501.$$

The supremum ranges over finite connected simple graphs with distinct cycle lengths. Both inequalities refer to this same graph supremum. The table below records the remaining work on the sharp error terms and the structural lemmas.

## Reproduce the checks

Use elan, Git and Python 3 on Linux or macOS. From this directory run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
lake env python3 ../verification/check_lean.py
```

The [verifier](../verification/check_lean.py) compiles each project module from source into a fresh temporary directory, with one single-threaded Lean process at a time. It samples resident memory every 50 ms and stops the compiler when a sample exceeds 2,200 MiB. The guard covers the proof build. Dependency downloads are a separate step. The toolchain and mathlib commit are pinned in this directory.

[Audit.lean](Audit.lean) reports the transitive axioms of selected mathematical results. The verifier accepts only Lean's standard `propext`, `Quot.sound` and `Classical.choice`. [PaperStatements.lean](DistinctCycleLengths/PaperStatements.lean) defines the propositions for Theorems 1.1–1.4. A proposition definition alone gives no proof.

Twelve of the 23 numbered results have complete proofs in this snapshot.

## Coverage by manuscript number

The middle column records results with Lean proof terms. The last column records what is still needed to establish the numbered statement in its full scope.

| Paper | Checked result | Remaining proof |
| --- | --- | --- |
| 1.1 | The normalized surplus converges to the supremum over all finite admissible seeds. [SubdivisionPacking](DistinctCycleLengths/SubdivisionPacking.lean) | Complete. |
| 1.2 | Strict positivity of the deficit for every positive integer order. [StrictDeficit](DistinctCycleLengths/StrictDeficit.lean) | The all-orders little-oh upper estimate. |
| 1.3 | The explicit two-sided error bound holds for every $k\ge4$. The executable rational function `searchCoefficient p` underestimates $C$ by at most $1/(p+1)$. Its exhaustive finite search is intended as a computability proof. [ExplicitMesh](DistinctCycleLengths/ExplicitMesh.lean) · [ComputableCoefficient](DistinctCycleLengths/ComputableCoefficient.lean) · [MeshGridSolver](DistinctCycleLengths/MeshGridSolver.lean) | The asymptotic upper bound $C^2-D_k=O(1/k)$, needed for the claimed two-sided order. |
| 1.4 | The graph supremum satisfies both bounds, including $\sqrt{2.45}<C$ from the submitted 18-row family. [CertificateFamily](DistinctCycleLengths/CertificateFamily.lean) · [NumericalTheorem](DistinctCycleLengths/NumericalTheorem.lean) | Complete. |
| 2.1 | For all large integer scales, actual subdivisions meet both copy-count bounds, the cost bound and disjointness of all cycle lengths. Their assembly gives the lower limit at every order. [PackingGeomSelection](DistinctCycleLengths/PackingGeomSelection.lean) · [PackingRealization](DistinctCycleLengths/PackingRealization.lean) · [PackingCriteria](DistinctCycleLengths/PackingCriteria.lean) | Complete. |
| 3.1 | At least $b(b+1)/2$ cycles in every cyclic block of rank $b$, and at least $b+1$ simple paths between any two distinct vertices. [MeshEarCount](DistinctCycleLengths/MeshEarCount.lean) · [MeshOpenPath](DistinctCycleLengths/MeshOpenPath.lean) | Complete. |
| 3.2 | The seed efficiency is at most four. The finite-clock construction produces actual metric cyclic blocks with unit capacity, at most $k^2$ cycles each, and the manuscript’s profit guarantee. [MetricCutoff](DistinctCycleLengths/MetricCutoff.lean) · [CutoffGrid](DistinctCycleLengths/CutoffGrid.lean) | Complete. |
| 3.3 | Poisson rounding to feasible LP weights with the prescribed profit loss, including forest contractions, cyclic blocks and preservation of binary cycle rank. [MeshCountableRounding](DistinctCycleLengths/MeshCountableRounding.lean) · [MeshCycleSpaceRank](DistinctCycleLengths/MeshCycleSpaceRank.lean) | Complete. |
| 4.1 | The adjacent-edge estimate is unconditional. The general estimates, with $c=1/4000$, follow from the stated disjoint-edge and deletable-edge graph inputs. [RigidCycleTransport](DistinctCycleLengths/RigidCycleTransport.lean) · [RigidCount](DistinctCycleLengths/RigidCount.lean) | Verification of the two graph inputs to the deletion argument. |
| 4.2 | Deleting the apex gives the required block, degree and rank bounds. The network pruning yields a tree with stations and the exact rank loss. [RigidReduction](DistinctCycleLengths/RigidReduction.lean) | Complete. |
| 4.3 | Rank loss across separators, recursive decomposition by two-vertex cuts, and the balanced choice on a branch tree. [StructureSumTree](DistinctCycleLengths/StructureSumTree.lean) · [StructureBalanced](DistinctCycleLengths/StructureBalanced.lean) | Recovering the required decomposition width and rank weights for every block. |
| 4.4 | All three integer path budgets follow from the rooted recurrences and rigid-node estimates. [NetworkPathBudget](DistinctCycleLengths/NetworkPathBudget.lean) | Realizing the hypotheses from every two-terminal network. |
| 4.5 | The two-tree transfer preserves rank and total length, with an injective, length-preserving lift of cycles. It also allows independent contractions of zero-length tree edges. [TreeStationCircuits](DistinctCycleLengths/TreeStationCircuits.lean) | Complete. |
| 4.6 | Simultaneous subsequence selection and uniform tail estimates for truncated measures. [StructureThresholds](DistinctCycleLengths/StructureThresholds.lean) | The structural extraction on the graph families. |
| 4.7 | — | Cost-sensitive cutoff for metric families. |
| 4.8 | Multiple rounds produce a matching of original hyperedges with a cumulative score bound under explicit load and overlap bounds. [RateMatching](DistinctCycleLengths/RateMatching.lean) | The estimates for the growing-rank subdivision lists and the final prescribed-order bound. |
| 4.9 | — | Packing stations and background blocks with uniform loss. |
| 4.10 | Poisson rounding preserves the low-rank test. Under cycle capacity, short blocks with many cycles obey the $4a^2/\delta$ cost bound. The all-orders rate follows from a uniform supply of meshes and the matching lemma. [RateMesh](DistinctCycleLengths/RateMesh.lean) · [ShortCycleBudget](DistinctCycleLengths/ShortCycleBudget.lean) · [PrescribedMesh](DistinctCycleLengths/PrescribedMesh.lean) | Construction and iteration of the exhaustion invariant. |
| 5.1 | Every admissible metric family of finite graph types with unit cycle capacity and positive cost satisfies $R^2/M\le C^2$. [MetricPacking](DistinctCycleLengths/MetricPacking.lean) · [NumericalTheorem](DistinctCycleLengths/NumericalTheorem.lean) | Complete. |
| 5.2 | All three parts for the spanning-tree law with conductances $1/x_e$ on finite connected multigraphs. This includes the marginal identities, cost inequality, sharp power and exponential probability bounds, and loops. [MetricTransfer](DistinctCycleLengths/MetricTransfer.lean) · [MetricTreeMarginals](DistinctCycleLengths/MetricTreeMarginals.lean) · [MetricTreeMatrix](DistinctCycleLengths/MetricTreeMatrix.lean) | Complete. |
| 5.3 | The price inequality for every metric multigraph given by its connected components, together with integrability, the exact integral and $C\leq\sqrt{\mathcal I}<1.6501<\sqrt3$. [MetricTreePrice](DistinctCycleLengths/MetricTreePrice.lean) · [TreeIntegral](DistinctCycleLengths/TreeIntegral.lean) · [TreeUpperBound](DistinctCycleLengths/TreeUpperBound.lean) | Complete. |
| 6.1 | The bipartite extremal surplus converges to $C/\sqrt2$ along all integer orders. [BipartiteLimit](DistinctCycleLengths/BipartiteLimit.lean) · [BipartiteDouble](DistinctCycleLengths/BipartiteDouble.lean) | Complete. |
| 6.2 | Every rank is realized. The equivalence between the two Big-O statements and the quadratic lower benchmark are unconditional. The full little-oh estimate follows from Theorem 1.2. [Assembly](DistinctCycleLengths/Assembly.lean) · [MinimumRate](DistinctCycleLengths/MinimumRate.lean) | An unconditional proof of the prescribed-order estimate in 1.2. |

External proof sources are credited in the [matrix-tree notice](DistinctCycleLengths/Vendor/README.md) and the [hypergraph-matching notice](DistinctCycleLengths/Vendor/HypergraphMatching/README.md). The independent [Python verifier](../certificates/) checks the five-graph data directly.
