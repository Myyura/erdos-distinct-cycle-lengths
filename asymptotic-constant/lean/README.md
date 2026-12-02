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
| 1.3 | Both explicit bounds hold for every $k\ge4$, and the executable rational lower approximations to $C$ converge with a certified error. The full inverse-linear order follows from two graph inputs of 4.1. [ExplicitMesh](DistinctCycleLengths/ExplicitMesh.lean) · [ComputableCoefficient](DistinctCycleLengths/ComputableCoefficient.lean) · [RigidConsequences](DistinctCycleLengths/RigidConsequences.lean) | Verify the two inputs to make the asymptotic upper error bound unconditional. |
| 1.4 | The graph supremum satisfies both bounds, including $\sqrt{2.45}<C$ from the submitted 18-row family. [CertificateFamily](DistinctCycleLengths/CertificateFamily.lean) · [NumericalTheorem](DistinctCycleLengths/NumericalTheorem.lean) | Complete. |
| 2.1 | For all large integer scales, actual subdivisions meet both copy-count bounds, the cost bound and disjointness of all cycle lengths. Their assembly gives the lower limit at every order. [PackingGeomSelection](DistinctCycleLengths/PackingGeomSelection.lean) · [PackingRealization](DistinctCycleLengths/PackingRealization.lean) · [PackingCriteria](DistinctCycleLengths/PackingCriteria.lean) | Complete. |
| 3.1 | At least $b(b+1)/2$ cycles in every cyclic block of rank $b$, and at least $b+1$ simple paths between any two distinct vertices. [MeshEarCount](DistinctCycleLengths/MeshEarCount.lean) · [MeshOpenPath](DistinctCycleLengths/MeshOpenPath.lean) | Complete. |
| 3.2 | The seed efficiency is at most four. The finite-clock construction produces actual metric cyclic blocks with unit capacity, at most $k^2$ cycles each, and the manuscript’s profit guarantee. [MetricCutoff](DistinctCycleLengths/MetricCutoff.lean) · [CutoffGrid](DistinctCycleLengths/CutoffGrid.lean) | Complete. |
| 3.3 | Poisson rounding to feasible LP weights with the prescribed profit loss, including forest contractions, cyclic blocks and preservation of binary cycle rank. [MeshCountableRounding](DistinctCycleLengths/MeshCountableRounding.lean) · [MeshCycleSpaceRank](DistinctCycleLengths/MeshCycleSpaceRank.lean) | Complete. |
| 4.1 | The adjacent-edge estimate is unconditional. The general estimates, with $c=1/4000$, follow from the stated disjoint-edge and deletable-edge graph inputs. [RigidCycleTransport](DistinctCycleLengths/RigidCycleTransport.lean) · [RigidCount](DistinctCycleLengths/RigidCount.lean) | Verification of the two graph inputs to the deletion argument. |
| 4.2 | Deleting the apex gives the required block, degree and rank bounds. The network pruning yields a tree with stations and the exact rank loss. [RigidReduction](DistinctCycleLengths/RigidReduction.lean) | Complete. |
| 4.3 | Every cyclic block of rank at least three admits a centroid expansion, constructed by recursive two-vertex cuts. The small, rigid, and heavy parallel-bundle cases give the balanced rank cut on the original edge labels with constant 256000, assuming the two graph inputs of 4.1. [StructureBlockCenter](DistinctCycleLengths/StructureBlockCenter.lean) · [StructurePaperCut](DistinctCycleLengths/StructurePaperCut.lean) | The two rigid-graph inputs of 4.1. |
| 4.4 | Expanding skeleton paths by independent paths in the actual networks gives an injection. A network with block closure has at least rank plus one terminal paths. All three integer budgets follow from the rooted recurrences and rigid-node estimates. [NetworkTerminalRank](DistinctCycleLengths/NetworkTerminalRank.lean). [NetworkPathBudget](DistinctCycleLengths/NetworkPathBudget.lean) | Realizing the hypotheses from every two-terminal network. |
| 4.5 | The two-tree transfer preserves rank and total length, with an injective, length-preserving lift of cycles. It also allows independent contractions of zero-length tree edges. [TreeStationCircuits](DistinctCycleLengths/TreeStationCircuits.lean) | Complete. |
| 4.6 | Simultaneous subsequence selection, uniform tail estimates for truncated measures, and a background cost bound from rank tightness. [StructureCostTail](DistinctCycleLengths/StructureCostTail.lean). [StructureThresholds](DistinctCycleLengths/StructureThresholds.lean) | The structural extraction on the graph families. |
| 4.7 | The cutoff on actual metric blocks preserves cycle capacity, bounds the cycle count by $k^2$ and gives the prescribed cost-sensitive profit loss. A family with summable cost, even with infinitely many graph types, has a finite output. [MetricCostCutoff](DistinctCycleLengths/MetricCostCutoff.lean) · [CutoffCountable](DistinctCycleLengths/CutoffCountable.lean) · [CutoffCycleInjection](DistinctCycleLengths/CutoffCycleInjection.lean) · [StructurePaperCut](DistinctCycleLengths/StructurePaperCut.lean) | The two rigid-graph inputs of 4.1 supply the balanced cut. |
| 4.8 | The upper mesh-error estimate of 1.3 supplies the late-stage lists. The matching proof assembles an actual graph on the prescribed number of vertices and bounds its deficit with the loss constant chosen before $L$. [RateGraphMatching](DistinctCycleLengths/RateGraphMatching.lean) · [PrescribedOrderMatching](DistinctCycleLengths/PrescribedOrderMatching.lean) · [RigidConsequences](DistinctCycleLengths/RigidConsequences.lean) | The two rigid-graph inputs of 4.1 supply the upper mesh-error estimate. |
| 4.9 | A station with block closure has at most $2^b$ terminal paths and at most $\binom p2$ cycles. A component cycle uses at most two stations. A weighted-centroid recursion partitions light stations into packets with edge-disjoint tree hulls. Their original edge labels give actual blocks and an Euler-rank lower bound. Measurable tour intervals bound the routing cost. The uniform tail criterion uses a common subsequence. [StationInternalCycles](DistinctCycleLengths/StationInternalCycles.lean) · [StationOrdinary](DistinctCycleLengths/StationOrdinary.lean) · [StationPackets](DistinctCycleLengths/StationPackets.lean) · [StationPacketPieces](DistinctCycleLengths/StationPacketPieces.lean) · [StationIntervals](DistinctCycleLengths/StationIntervals.lean) · [StationLimitCutoffs](DistinctCycleLengths/StationLimitCutoffs.lean) | The short-cycle injection and moment estimate for the geometric families, the cycle budget for mixed blocks, and assembly of the metric packet family. |
| 4.10 | Starting from near-optimal finite block sources, the two cutoffs and the short-cycle capacity bound force a positive amount of high-rank mass whenever the desired mesh is absent. [ExhaustionSources](DistinctCycleLengths/ExhaustionSources.lean) · [ExhaustionExtract](DistinctCycleLengths/ExhaustionExtract.lean) | Iterating the descent using the structural and packet estimates of 4.6 and 4.9. |
| 5.1 | Every admissible metric family of finite graph types with unit cycle capacity and positive cost satisfies $R^2/M\le C^2$. [MetricPacking](DistinctCycleLengths/MetricPacking.lean) · [NumericalTheorem](DistinctCycleLengths/NumericalTheorem.lean) | Complete. |
| 5.2 | All three parts for the spanning-tree law with conductances $1/x_e$ on finite connected multigraphs. This includes the marginal identities, cost inequality, sharp power and exponential probability bounds, and loops. [MetricTransfer](DistinctCycleLengths/MetricTransfer.lean) · [MetricTreeMarginals](DistinctCycleLengths/MetricTreeMarginals.lean) · [MetricTreeMatrix](DistinctCycleLengths/MetricTreeMatrix.lean) | Complete. |
| 5.3 | The price inequality for every metric multigraph given by its connected components, together with integrability, the exact integral and $C\leq\sqrt{\mathcal I}<1.6501<\sqrt3$. [MetricTreePrice](DistinctCycleLengths/MetricTreePrice.lean) · [TreeIntegral](DistinctCycleLengths/TreeIntegral.lean) · [TreeUpperBound](DistinctCycleLengths/TreeUpperBound.lean) | Complete. |
| 6.1 | The bipartite extremal surplus converges to $C/\sqrt2$ along all integer orders. [BipartiteLimit](DistinctCycleLengths/BipartiteLimit.lean) · [BipartiteDouble](DistinctCycleLengths/BipartiteDouble.lean) | Complete. |
| 6.2 | Every rank is realized. The equivalence between the two Big-O statements and the quadratic lower benchmark are unconditional. The full little-oh estimate follows from Theorem 1.2. [Assembly](DistinctCycleLengths/Assembly.lean) · [MinimumRate](DistinctCycleLengths/MinimumRate.lean) | An unconditional proof of the prescribed-order estimate in 1.2. |

External proof sources are credited in the [matrix-tree notice](DistinctCycleLengths/Vendor/README.md) and the [hypergraph-matching notice](DistinctCycleLengths/Vendor/HypergraphMatching/README.md). The independent [Python verifier](../certificates/) checks the five-graph data directly.
