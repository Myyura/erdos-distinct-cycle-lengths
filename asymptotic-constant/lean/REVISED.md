# Verification of the revised manuscript

This record uses the numbering of the revised manuscript, *The asymptotic constant in Erdős’s problem on distinct cycle lengths*. The [v1 table](README.md) uses the numbering of arXiv:2611.39523v1. Both versions use the same definitions of the simple-graph extremal function and the sharp coefficient.

| Revised result | Kernel-checked declarations and scope |
| --- | --- |
| Theorem 1.1 | [V2Order.lean](DistinctCycleLengths/V2Order.lean), `V2.theorem_1_1`, gives convergence at all integer orders and states the finite-graph least upper bound explicitly. |
| Theorem 1.2 | [V2Order.lean](DistinctCycleLengths/V2Order.lean), `V2.theorem_1_2`, combines the prescribed-order asymptotic with the explicit two inequalities for every positive integer, including orders one and two. |
| Lemma 2.1 and Corollary 2.2 | The v1 packing-subdivision lemma and bipartite limit are `lemma_2_1`, `lemma_2_1_realization`, and `corollary_6_1`. |
| Sections 3–4 | The mesh, structural, cutoff and matching proofs use the [existing audited v1 declarations](README.md#theorem-index), including the graph realization and recursive exhaustion. |
| Theorem 1.3 | [V2Packing.lean](DistinctCycleLengths/V2Packing.lean), `V2.proposition_5_1`, identifies both packing suprema with the square of the graph coefficient. [V2OptimalPrice.lean](DistinctCycleLengths/V2OptimalPrice.lean), `V2.theorem_1_3`, joins both suprema, the attained minimum, a minimizing price bounded by two, and the two explicit mesh inequalities and their inverse-linear order in one statement. |
| Lemma 5.3 | [V2Packing.lean](DistinctCycleLengths/V2Packing.lean), `V2.lemma_5_3`, proves weak duality for Borel prices covering every connected multigraph with positive edge lengths. |
| Theorem 5.4 | [V2RationalCompleteness.lean](DistinctCycleLengths/V2RationalCompleteness.lean), `V2.theorem_5_4` and `V2.rational_table_value`, prove approximation of every admissible packing by finite rational tables with a common interval, preserving capacity and the cost bound, and identify their profit supremum. |
| Theorem 5.6 | [V2PriceDual.lean](DistinctCycleLengths/V2PriceDual.lean), [V2PriceCap.lean](DistinctCycleLengths/V2PriceCap.lean), [V2Price.lean](DistinctCycleLengths/V2Price.lean) and [V2PriceLimit.lean](DistinctCycleLengths/V2PriceLimit.lean) prove finite mesh duality, bounded slot prices, Poisson rounding, and price recovery. [V2OptimalPrice.lean](DistinctCycleLengths/V2OptimalPrice.lean), `V2.theorem_5_6`, obtains the global pointwise Borel price, bounded by two, whose integral equals C². |
| Theorem 5.5 and Corollary 5.7 | [V2BlockTruncation.lean](DistinctCycleLengths/V2BlockTruncation.lean), `V2.theorem_5_5` and `V2.corollary_5_7`, prove the strict profit gap and the lower bound on every price tail with the same positive constant. [V2LargeGirth.lean](DistinctCycleLengths/V2LargeGirth.lean) constructs the required dense large-girth connected graph. |
| Section 6, five-graph lower bound | [V2FiveGraph.lean](DistinctCycleLengths/V2FiveGraph.lean), `coefficient_lower_bound`, checks the revised nine-row packing, its cycle capacities, rank and cost. It gives C² ≥ 70379887/28725000. |
| Proposition 8.2 | [V2PrescribedSubgraph.lean](DistinctCycleLengths/V2PrescribedSubgraph.lean), `V2.proposition_8_2`, gives a graph at the specified order containing an induced copy of the prescribed graph, with the stated loss and an explicit constant of 64. [V2VertexRelease.lean](DistinctCycleLengths/V2VertexRelease.lean) proves the finite reduction while retaining the surviving cycle spectrum. |
| Corollary 8.1 | The v1 declaration `DistinctCycleLengths.corollary_6_2` gives the rank–order inversion and bounded-error equivalence. |

## Numerical interval

The manuscript gives \(1.575237708669818346654938<C<1.57659245849\). The following table records the Lean proof status of each numerical claim.

| Result | Verified in Lean | Remaining graph comparison |
| --- | --- | --- |
| Proposition 7.1, lower bound | All 969 fixed and 3,150 moving rows form a single admissible family of connected graphs with positive joint edge lengths and exact pre-completion profit. Lean checks the final sweep over 15,365 cells, the rounded row totals, the short-cycle demand and the rational target. It proves the profit of the completed packing whenever the given residual capacity is available. | Bound the full cycle measures of those rows by the densities used in the arithmetic sweep, with the corresponding integral estimates. |
| Corollary 7.2, upper bound | The rational hull, its analytic exponential envelope and the entire positive-axis integral are verified. The integral is at most \(2.4856437801652563\). The two-state labels propagate through all required decompositions. The resulting theorem has one graph hypothesis, payment on every simple 3-connected graph without a nontrivial three-edge cut. | Supply this hypothesis from the finite catalogue, its exhaustiveness and the companion high-rank induction. |

For the lower bound, the exact combined graph profit, the completed profit theorem and the rounded ledger are separate declarations. [Physical packing](DistinctCycleLengths/V2K14PhysicalPacking.lean) · [Completion and feasibility](DistinctCycleLengths/V2CompletedPacking.lean) · [Exact primitive](DistinctCycleLengths/V2CompletionPrimitive.lean) · [Certified ledger](DistinctCycleLengths/V2K14CertifiedLedger.lean)

The affine spectra are checked on the actual edge sets. The first 1,718 moving rows selected by edge count have 53,810 cycle occurrences. All 44 additional tetrahedron laws have their prescribed uniform cycle marginals. The projection densities of the 34 fixed spherical laws are verified as measures on all Borel sets. [Affine spectra](DistinctCycleLengths/V2K14MovingSpectra.lean) · [Tetrahedron laws](DistinctCycleLengths/V2K14TetraPacking.lean) · [Spherical cycle measures](DistinctCycleLengths/V2K14FixedSphereSpectrum.lean)

For the upper bound, the five actual generators reduce to 805 small-deficit multiplicity vectors. Rational chords through 72 vertices bound all their lines. The certified area uses 915 dyadic tree nodes and an analytic tail after length 40. The mean line inequality holds for all finite mixtures of the generated labels. [Generators](DistinctCycleLengths/V2TwoStateGenerators.lean) · [Catalogue and hull](DistinctCycleLengths/V2HullCoverage.lean) · [Mixtures](DistinctCycleLengths/V2LabelMixtures.lean) · [Area and final comparison](DistinctCycleLengths/V2CertifiedArea.lean)

The graph proof includes descent along proper three-edge cuts, SPQR two-sums, parallel edges, small skeletons and passage across blocks. Explicit payments are available on the tetrahedron and K₃,₃. Every complete graph of order at least 66 has a payment. The dense deletion step transfers witnesses on edge-deleted graphs to their parent. [All-block reduction](DistinctCycleLengths/V2AllBlockPayment.lean) · [Finite graph payments](DistinctCycleLengths/V2FiniteKernelRows.lean) · [Complete graphs](DistinctCycleLengths/V2KernelClique.lean) · [Deletion](DistinctCycleLengths/V2KernelDeletionLifting.lean)

## Reproduction

Run the [serial verifier](README.md#reproduce-the-verification) to rebuild the project and audit the transitive axioms. The [numerical inputs](../verification/inputs/) and [generators](../verification/) allow the data declarations to be regenerated. The Lean proofs check the resulting witnesses in the kernel.
