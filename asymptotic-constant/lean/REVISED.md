# Verification of the revised manuscript

This record uses the numbering of the revised manuscript, *The asymptotic constant in Erdős’s problem on distinct cycle lengths*. The [v1 table](README.md) uses the numbering of arXiv:2611.39523v1. Both versions use the same definitions of the simple-graph extremal function and the sharp coefficient.

| Revised result | Kernel-checked declarations and scope |
| --- | --- |
| Theorem 1.1 | The v1 declaration `DistinctCycleLengths.theorem_1_1` proves convergence at all integer orders and the finite-graph supremum formula. |
| Theorem 1.2 | [V2Order.lean](DistinctCycleLengths/V2Order.lean), `V2.theorem_1_2`, combines the prescribed-order asymptotic with the explicit two inequalities for every positive integer, including orders one and two. |
| Theorem 1.3, packing and finite approximation | [V2Packing.lean](DistinctCycleLengths/V2Packing.lean), `V2.proposition_5_1`, identifies both packing suprema with the square of the graph coefficient. The original `theorem_1_3` proves the mesh bounds and their inverse-linear order. |
| Lemma 5.3 | [V2Packing.lean](DistinctCycleLengths/V2Packing.lean), `V2.lemma_5_3`, proves weak duality for Borel prices covering every connected multigraph with positive edge lengths. |
| Theorem 5.6, finite dual and analytic steps | [V2PriceDual.lean](DistinctCycleLengths/V2PriceDual.lean), [V2PriceCap.lean](DistinctCycleLengths/V2PriceCap.lean), [V2Price.lean](DistinctCycleLengths/V2Price.lean) and [V2PriceLimit.lean](DistinctCycleLengths/V2PriceLimit.lean) prove finite mesh duality, bounded slot prices, Poisson rounding, and price recovery from a bounded primitive satisfying the dilation inequalities. |
| Section 6, five-graph lower bound | [V2FiveGraph.lean](DistinctCycleLengths/V2FiveGraph.lean), `coefficient_lower_bound`, checks the revised nine-row packing, its cycle capacities, rank and cost. It gives C² ≥ 70379887/28725000. |
| Section 7 and Appendix B, two-state upper bound | [V2TwoState.lean](DistinctCycleLengths/V2TwoState.lean) verifies the two joining budgets, the conversion of cycle loads into graphwise coverage, and the final rational comparison given a global price and its area bound. |
| Corollary 8.1 | The v1 declaration `DistinctCycleLengths.corollary_6_2` gives the rank–order inversion and bounded-error equivalence. |

The revised numerical bounds from the large packing and the two-state price require additional Lean proofs. In particular, the assumptions of `V2.TwoState.coefficient_lt_of_area` include the global price and its integral bound. The low-rank census, the induction over all irreducible kernels, and the evaluated price envelope are part of that outstanding proof. The fixed-block-rank gap, the price-tail corollary, and the prescribed-subgraph proposition also require new proofs.

Run the [serial verifier](README.md#reproduce-the-verification) to rebuild the modules and inspect their transitive axiom dependencies.
