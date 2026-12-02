# Third-party Lean proofs

The toolchain and mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The following sources were adapted to the same toolchain and are compiled during the proof audit.

| Material | Provenance and license |
| --- | --- |
| Cauchy–Binet and the matrix-tree theorem | Five modules adapted from Carles Marín’s formalizations. [Source mapping and license](DistinctCycleLengths/Vendor/README.md) |
| Almost-perfect matching for uniform hypergraphs | Six modules adapted from Sergey Norin and Raphael Steiner’s *LinearHadwiger*. [Source mapping and license](DistinctCycleLengths/Vendor/HypergraphMatching/README.md) |
| Finite Menger theorem | The modules MengerFlow, MengerSplit, MengerLinkage, MengerProjection and MengerTheorem adapt the finite flow, vertex splitting and path linkage proofs from the same upstream revision. Each header identifies its source. [Upstream](https://github.com/snorin239/LinearHadwiger/tree/9ef0db5fbaba0c4bc15248b9ea83933c262559c1) · [Apache-2.0 license](LICENSE-LinearHadwiger) |
