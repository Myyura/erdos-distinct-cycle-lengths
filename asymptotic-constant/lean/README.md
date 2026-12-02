# Lean formalization of the asymptotic-constant paper

This is a partial formalization of the [submitted paper](../paper.pdf). The strongest checked numerical conclusion for the graph extremal problem is

$$C\leq\sqrt{\mathcal I}<1.6501,\qquad \mathcal I=2+2e^2\int_2^\infty e^{-t}/t\,dt.$$

Here Lean defines $C$ by the supremum over actual finite connected simple graphs. It identifies unoriented cycles by their edge sets. The five-graph lower-bound certificate also has a checked unit-capacity measure and efficiency greater than $2.45$. Transferring that efficiency to $C^2$ requires the metric packing lemma.

## Reproduce the checks

Use elan, Git and Python 3 on Linux or macOS. From this directory run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
lake env python3 ../verification/check_lean.py
```

The [verifier](../verification/check_lean.py) compiles each project module from source into a fresh temporary directory, with one single-threaded Lean process at a time. It samples resident memory every 50 ms and stops the compiler when a sample exceeds 2,200 MiB. The guard covers the proof build. Dependency downloads are a separate step. The toolchain and mathlib commit are pinned in this directory.

[Audit.lean](Audit.lean) reports the transitive axioms of selected mathematical results. The verifier accepts only Lean's standard `propext`, `Quot.sound` and `Classical.choice`. [PaperStatements.lean](DistinctCycleLengths/PaperStatements.lean) defines the propositions for Theorems 1.1–1.4. A proposition definition alone gives no proof.

Complete numbered results include Lemmas 3.1, 4.5 and 5.2 and Corollary 5.3. The remaining rows indicate which conclusions or hypotheses are still outstanding.

## Coverage by manuscript number

The middle column records results with Lean proof terms. The last column records what is still needed to establish the numbered statement in its full scope.

| Paper | Checked result | Remaining proof |
| --- | --- | --- |
| 1.1 | Attainment, connectedness, the bound $r\leq2\sqrt m-1$, and the upper limit at $C$. The all-orders limit follows given single-seed propagation. [Extremal](DistinctCycleLengths/Extremal.lean) · [SeedBound](DistinctCycleLengths/SeedBound.lean) · [Limit](DistinctCycleLengths/Limit.lean) | Propagation of every seed to all sufficiently large orders. Explicit cacti already give $\liminf a_n\ge\sqrt2$. [Cactus](DistinctCycleLengths/Cactus.lean) |
| 1.2 | The pointwise strict inequality follows from the augmented-graph packing estimate. [Limit](DistinctCycleLengths/Limit.lean) | The augmented estimate and the all-orders little-oh bound. |
| 1.3 | The finite program, attainment of its real optimum, approximation by rational grid solutions and the unconditional inequality $D_{4k}\ge D_k+1/(2k)-1/(16k^2)$ for $k>0$. [MeshCatalog](DistinctCycleLengths/MeshCatalog.lean) · [MeshOptimum](DistinctCycleLengths/MeshOptimum.lean) · [MeshEarCount](DistinctCycleLengths/MeshEarCount.lean) | Comparison with $C^2$, both mesh-error estimates and the asymptotic rate. |
| 1.4 | The entire upper bound, including the decimal estimate. Exact profit, capacity and efficiency of the proposed lower-bound family. [TreeUpperBound](DistinctCycleLengths/TreeUpperBound.lean) · [CertificateDensity](DistinctCycleLengths/CertificateDensity.lean) | Realization of the lower bound via 5.1. |
| 2.1 | Geometric slot identities, simultaneous choice of a low-deficit, low-cost class, and padding a family at integer scales to every order. [Propagation](DistinctCycleLengths/Propagation.lean) · [ClassSelection](DistinctCycleLengths/ClassSelection.lean) | Construction and colouring of the subdivision hypergraph, and assembly for the general family. |
| 3.1 | At least $b(b+1)/2$ cycles in every cyclic block of rank $b$, and at least $b+1$ simple paths between any two distinct vertices. [MeshEarCount](DistinctCycleLengths/MeshEarCount.lean) · [MeshOpenPath](DistinctCycleLengths/MeshOpenPath.lean) | Complete. |
| 3.2 | The seed rank bound implies the stated ceiling on seed efficiency. [SeedBound](DistinctCycleLengths/SeedBound.lean) | Construction of the cut metric family with the stated loss. |
| 3.3 | Integer subdivisions preserve cycles bijectively and preserve the cyclic-block condition. [MeshSubdivisionGraph](DistinctCycleLengths/MeshSubdivisionGraph.lean) · [MeshSubdivisionBlock](DistinctCycleLengths/MeshSubdivisionBlock.lean) | Rounding a general metric family, including zero-edge contractions and profit control. |
| 4.1 | — | Cycle counts through specified edges in rigid skeletons. |
| 4.2 | — | Rigid apex reduction with rank-loss accounting. |
| 4.3 | — | Balanced low-loss edge partition. |
| 4.4 | — | Terminal-path budgets in the rooted decomposition. |
| 4.5 | The two-tree transfer preserves rank and total length, with an injective, length-preserving lift of cycles. It also allows independent contractions of zero-length tree edges. [TreeStationCircuits](DistinctCycleLengths/TreeStationCircuits.lean) | Complete. |
| 4.6 | — | Structural extraction along a subsequence. |
| 4.7 | — | Cost-sensitive cutoff for metric families. |
| 4.8 | — | Multistage matching at a prescribed order. |
| 4.9 | — | Packing stations and background blocks with uniform loss. |
| 4.10 | — | The inductive exhaustion step. |
| 5.1 | The particular five-graph family's actual cycle measure, rank and cost integrals satisfy the hypotheses. [CertificateGraphs](DistinctCycleLengths/CertificateGraphs.lean) · [CertificateDensity](DistinctCycleLengths/CertificateDensity.lean) | The universal metric-family implication $R^2/M\le C^2$. |
| 5.2 | All three parts for the spanning-tree law with conductances $1/x_e$ on finite connected multigraphs. This includes the marginal identities, cost inequality, sharp power and exponential probability bounds, and loops. [MetricTransfer](DistinctCycleLengths/MetricTransfer.lean) · [MetricTreeMarginals](DistinctCycleLengths/MetricTreeMarginals.lean) · [MetricTreeMatrix](DistinctCycleLengths/MetricTreeMatrix.lean) | Complete. |
| 5.3 | The price inequality for every metric multigraph given by its connected components, together with integrability, the exact integral and $C\leq\sqrt{\mathcal I}<1.6501<\sqrt3$. [MetricTreePrice](DistinctCycleLengths/MetricTreePrice.lean) · [TreeIntegral](DistinctCycleLengths/TreeIntegral.lean) · [TreeUpperBound](DistinctCycleLengths/TreeUpperBound.lean) | Complete. |
| 6.1 | The exact even-slot identity. [Propagation](DistinctCycleLengths/Propagation.lean) | Both bounds for the bipartite extremal limit. |
| 6.2 | Every rank is realized. The equivalence between the two Big-O statements and the quadratic lower benchmark are unconditional. The full little-oh estimate follows from Theorem 1.2. [Assembly](DistinctCycleLengths/Assembly.lean) · [MinimumRate](DistinctCycleLengths/MinimumRate.lean) | An unconditional proof of the prescribed-order estimate in 1.2. |

The [matrix-tree source credits and license](DistinctCycleLengths/Vendor/README.md) identify the external Lean modules used in the upper bound. The independent [Python verifier](../certificates/) also checks the five-graph certificate directly from the manuscript data.
