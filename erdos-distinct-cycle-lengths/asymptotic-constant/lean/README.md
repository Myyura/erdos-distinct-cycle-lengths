# Lean proofs for the asymptotic constant

The three main theorems concern the extremal function $f_s(n)$ for simple graphs with distinct cycle lengths and its sharp coefficient $C$. Their Lean statements use these graph-theoretic definitions. Section 7 has separate declarations for the numerical endpoints, with the hypotheses listed below. [Article on arXiv](https://arxiv.org/abs/2611.39523) · [Theorem index](#theorem-index) · [Numerical interval](#numerical-interval) · [Build instructions](#reproduce-the-verification)

## Theorem index

Names below are relative to the namespace `DistinctCycleLengths`. Import `DistinctCycleLengths.CurrentPaper` for the three main theorems. The declarations indexed by the numbering of Sections 4, 6 and 7 are collected in [CurrentNumbering.lean](DistinctCycleLengths/CurrentNumbering.lean).

| Paper | Lean statement and proof |
| --- | --- |
| Theorem 1.1 | `CurrentPaper.theorem_1_1` proves convergence along all integer orders to the supremum of the admissible finite-graph ratios. [Statement](DistinctCycleLengths/CurrentPaper.lean) |
| Theorem 1.2 | `CurrentPaper.theorem_1_2` gives the strict upper bound for every positive order and the lower bound with error $O(\sqrt{n/(\log n\,\log\log n)})$ for all sufficiently large orders. [Statement](DistinctCycleLengths/CurrentPaper.lean) |
| Theorem 1.3 | `CurrentPaper.theorem_1_3` identifies $C^2$ with the supremum of the packing profits and the minimum integral of a cycle price. It gives a minimizing price bounded by two and the finite mesh estimates. [Statement with interval capacities](DistinctCycleLengths/CurrentPaper.lean) · [Price and mesh proof](DistinctCycleLengths/V2OptimalPrice.lean) |
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_realization` and `lemma_2_1_raw_capacity` give the packing bound, the simultaneous subdivision construction and the unsmoothed capacity criterion. [Packing subdivisions](DistinctCycleLengths/PaperNumbered.lean) |
| Corollary 2.2 | `corollary_6_1` proves that the normalized bipartite surplus converges to $C/\sqrt{2}$. [Bipartite limit](DistinctCycleLengths/BipartiteLimit.lean) |
| Lemmas 3.1–3.3 | `lemma_3_1` counts cycles and terminal paths in a block. `lemma_3_2` proves the cycle cutoff with its profit bound. `lemma_3_3` and `lemma_3_3_sample` round the metric family while controlling capacity and rank. [Statements](DistinctCycleLengths/PaperNumbered.lean) |
| Lemmas 3.4–3.5 | `lemma_4_1` counts cycles through marked edges in a rigid skeleton. `lemma_4_3` gives a balanced cut with bounded rank loss. [Skeleton counts and cuts](DistinctCycleLengths/PaperMeshTheorem.lean) |
| Lemma 3.6 | `CurrentPaper.lemma_3_6` gives the cutoff with bounded cost and a length-preserving cycle injection for each sample. [Cutoff](DistinctCycleLengths/CurrentCutoffMatching.lean) |
| Proposition 4.1 | `CurrentPaper.proposition_4_1` identifies the suprema of packing profit and squared rank divided by cost with $C^2$. [Packing value](DistinctCycleLengths/V2Packing.lean) |
| Definition 4.2 and Lemma 4.3 | `V2.IsCyclePrice` expresses the graph inequality for a nonnegative Borel price integrable on the positive axis. `CurrentPaper.lemma_4_3` proves weak duality. [Definition and proof](DistinctCycleLengths/V2Packing.lean) |
| Theorem 4.4 | `CurrentPaper.theorem_4_4` approximates an admissible packing by finite rational tables at bounded cost. `V2.rational_table_value` identifies their profit supremum. [Rational tables](DistinctCycleLengths/V2RationalCompleteness.lean) |
| Theorem 4.5 | `CurrentPaper.theorem_4_5` proves a strict profit gap for every fixed bound on block rank. [Rank truncation](DistinctCycleLengths/V2BlockTruncation.lean) |
| Theorem 4.6 | `CurrentPaper.theorem_4_6` gives a bounded Borel price with integral $C^2$. [Finite duality](DistinctCycleLengths/V2PriceDual.lean) · [Attainment](DistinctCycleLengths/V2OptimalPrice.lean) |
| Corollary 4.7 | `CurrentPaper.corollary_4_7` gives a positive lower bound on the tail integral of every cycle price. [Tail estimate](DistinctCycleLengths/V2BlockTruncation.lean) |
| Section 5 | `V2FiveGraph.coefficient_lower_bound` proves $C^2\ge70379887/28725000$ from the nine rows. `V2FiveGraph.lai_liu_strict` excludes the proposed value $\sqrt{22}/3$. [Five-graph packing](DistinctCycleLengths/V2FiveGraph.lean) |
| Lemma 6.1 | `CurrentPaper.lemma_6_1` deduces the prescribed-order bound with the floor of the logarithmic scale from a stronger verified error estimate. [Statement](DistinctCycleLengths/CurrentNumbering.lean) · [Proof](DistinctCycleLengths/CurrentCutoffMatching.lean) |
| Proposition 7.1 and Corollary 7.2 | The [numerical interval](#numerical-interval) gives the endpoint declarations, witnesses and hypotheses. |
| Corollary 8.1 | `CurrentPaper.corollary_8_1` proves the error estimate for prescribed rank and its equivalence with the bounded-error assertion at prescribed order. [Statement](DistinctCycleLengths/CurrentPaper.lean) |
| Proposition 8.2 | `V2.proposition_8_2` constructs a graph containing an induced copy of the prescribed graph, with an explicit loss constant of 64. [Construction](DistinctCycleLengths/V2PrescribedSubgraph.lean) |

## Numerical interval

**Proposition 7.1.** Appendix A uses 964 fixed rows and 3,150 moving rows. Exact rational integration and rescaling of this witness give $C>1.575237740911354$. The Lean proof of the printed claim $C>1.575237$ uses a separate witness with 969 fixed rows and the same moving rows. Its declaration `CurrentPaper.proposition_7_1` takes `FixedProfile.CoversFixed` as a hypothesis. This is the comparison of the fixed cycle measure with its coarse and fine density envelopes. Lean checks the moving rows, the residual integrals, and the capacity needed for completion. [Lean declaration](DistinctCycleLengths/CurrentNumbering.lean) · [Fixed and moving density checks](../verification/certificates/packing/README.md#fixed-graph-marginals) · [Packing replay for Appendix A](../verification/verify_rescaled_lower.py)

**Corollary 7.2.** Lean checks the two-state payments for all 8,036 catalogue graphs and reduces the product calculation to 805 multiplicity vectors. The Lean area proof bounds the integral by $2.4856437801652563$. Appendix B obtains $2.4856437801253596$ by a rational trapezoid sum. Both give $C<1.57659245849$. The Lean declaration `coefficient_bound_of_off_catalogue_entropy` takes `OffCatalogueEntropy` as a hypothesis. Appendix C, §1, equation (1) states the required theorem on irreducible kernels outside the catalogue, and the remainder of Appendix C proves it. [Catalogue and upper endpoint](DistinctCycleLengths/V2C8FullCatalogue.lean) · [Lean area proof](DistinctCycleLengths/V2CertifiedArea.lean) · [Two-state certificate](../verification/certificates/two-state/README.md) · [Trapezoid replay for Appendix B](../verification/verify_trapezoid_upper.py)

`CurrentPaper.interval_of_fixed_and_off_catalogue` combines the two hypotheses to prove $1.575237708669818346654938<C<1.57659245849$ for the graph coefficient. `CurrentPaper.prescribed_order_of_packing_and_kernel` gives $f_s(n)>n+1.575237\sqrt n$ for all sufficiently large $n$ and $f_s(n)<n+1.5766\sqrt n$ for every $n\ge1$. [Combined interval](DistinctCycleLengths/CurrentPhysicalInterval.lean) · [Bounds at prescribed orders](DistinctCycleLengths/CurrentNumbering.lean)

## Reproduce the verification

Run the following from this directory on macOS or Linux with elan, Git and Python 3 installed. These commands fetch the pinned mathlib dependencies, build the project sources needed by Theorems 1.1–1.3, and report their transitive axioms.

```sh
lake exe cache get $(python3 ../verification/check_lean.py --main-theorems --imports)
lake env python3 ../verification/check_lean.py --main-theorems
```

For the numerical replay and the full Lean audit, run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

The checker runs one Lean process at a time with a 2,800 MiB resident-memory limit. The audit records the digest of 8,049 proof sources and the transitive axioms of 481 declarations. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. [Audit record](../verification/results/lean-audit.txt) · [Audit source](Audit.lean) · [Verifier](../verification/check_lean.py) · [Third-party proofs](THIRD_PARTY.md)
