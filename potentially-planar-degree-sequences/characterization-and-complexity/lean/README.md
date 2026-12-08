# Lean verification

The Lean 4 companion to *Potentially planar degree sequences: characterization and complexity* uses `import PlanarDegreeSequences`. Run these commands from this directory. [Elan](https://github.com/leanprover/elan) selects Lean 4.34.1, and the [Lake manifest](lake-manifest.json) pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the transitive axiom dependencies of the principal declarations. The [verification instructions](../verification/README.md) cover the full kernel replay, source checksums and independent computational checks.

## Theorem index

| Paper | Lean declarations and sources |
| --- | --- |
| Theorem 1.1. Strong NP-completeness at sum $6n-12$ | [Reduction and promises](packages/planarity/HardnessResult.lean), [unary reduction](packages/planarity/UnaryHardness.lean), [certificate verifier](packages/planarity/RawVerifierResult.lean) |
| Theorem 1.2. Subexponential recognition and labelled construction | [Acceptance, labelled edges and running time](packages/planarity/WireOutput.lean) |
| Theorem 2.1. Ordered interval criterion | [Equivalence with a successful run](packages/planarity/RowRecognition.lean) |
| Proposition 2.2. Thirteen-vertex midpoint obstruction | [No family of simultaneous affine inequalities suffices](packages/planarity/MidpointResult.lean), [endpoint witnesses](packages/planarity/MidpointWitnesses.lean), [minimum repair budget of one](PlanarDegreeSequences/MidpointRepair.lean) (`MidpointRepair.minimum_is_one`) |
| Theorem 2.3. Arithmetic criterion in the degrees | [Finite difference of a determinant](packages/planarity/TraceDeterminant.lean) |
| Lemma 3.1. Exact minimum subdivision budget | [Attainment and equality with the support formula](PlanarDegreeSequences/Support.lean), [suppression](PlanarDegreeSequences/SupportSuppress.lean), [expansion](PlanarDegreeSequences/SupportExpand.lean) |
| Theorems 3.2–3.3. The first two sparse layers beyond the Bar-Noy bound | [Full classification](packages/sparse/FullBoundary.lean), [quantifiers and exception list](../verification/AuditEG.lean) |
| Corollary 3.4. Eight core vertices suffice at the upper layer | [Threshold and seven-core examples](packages/sparse/BoundaryCorollaries.lean), [the $p-6$ budget for maximal-sum lists](PlanarDegreeSequences/Budget.lean) |
| Proposition 3.5 and Section 5. The fixed-order spectrum and extremal budget | [Lists attaining prescribed budgets](PlanarDegreeSequences/Spectrum.lean), [the two bounds on the maximum](PlanarDegreeSequences/Extremal.lean) |
| Lemmas 4.1–4.3. Encoding and eliminating prescribed edges | [Encoding](packages/recognition/SourceMap.lean), [converse](packages/recognition/SourceConverse.lean), [inverting a stellation](packages/planarity/StellationResult.lean), [edge elimination](packages/planarity/EliminationResult.lean) |
| Corollary A.1 and Appendix A.1. Maximal planar graphs and planar 3-trees | [Hardness and certificates](packages/planarity/TargetLanguagesResult.lean), [stacked realizations](packages/planarity/TargetStackedBridge.lean), [decision table and fixed-type cost](packages/planarity/StackedTableResult.lean) |
| Theorem A.2. Hardness for each fixed positive budget and for $p/29-1$ when $29$ divides $p$ | [Both reductions and their promises](PlanarDegreeSequences/FixedComplexity.lean), [geometric correctness](PlanarDegreeSequences/FixedResult.lean), [NP verifier](PlanarDegreeSequences/FixedVerifier.lean) |
| Lemmas D.1–D.2. Partial triangulations and the boundary catalogue | [Face transitions](packages/planarity/FaceSearch.lean), [catalogue](packages/planarity/CatalogueResult.lean) |
| Corollary D.3. Listing the degree multisets once each in subexponential total time | [Output specification, count bounds and running time](packages/planarity/ListingResult.lean) |

## Verification scope

The proofs use a common [finite simple graph model](packages/graphs/SparseBoundary/Graph.lean). The [Wagner bridge](packages/planarity/EmbeddingBridge.lean) relates forbidden minors to the embedding model. Three statement types expose the classical inputs used in the paper. Completeness of the interval rule assumes a [canonical ordering](packages/planarity/CanonicalRow.lean), completeness of the search assumes a [cost-weight planar separator](packages/planarity/SeparatorInput.lean), and the determinant criterion assumes the [weighted matrix-tree expansion](packages/planarity/KirchhoffInput.lean). Lean checks each implication with its input as a hypothesis.

The hardness statements provide explicit polynomial reductions from SAT and polynomially bounded bit certificates. Running-time declarations charge elementary operations in the recognition library. The paper uses SAT completeness and the simulation of these operations to state the conventional complexity consequences. The [planar 3-tree application](packages/planarity/TargetLanguagesThreeTree.lean) invokes the classical equivalence with sequential face insertion. The sparse proof checks the classification on all orders. Section 3 gives the word-RAM time bound for its histogram algorithm. [Third-party sources and licenses](THIRD_PARTY.md)
