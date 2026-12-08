# Almost-perfect matching for uniform hypergraphs

The six Lean files in this directory are adapted from Sergey Norin and Raphael Steiner's [LinearHadwiger](https://github.com/snorin239/LinearHadwiger/tree/9ef0db5fbaba0c4bc15248b9ea83933c262559c1), commit `9ef0db5fbaba0c4bc15248b9ea83933c262559c1`. The license is [Apache 2.0](LICENSE). Each file preserves the original Lean declaration namespaces.

| Local file | Upstream source |
| --- | --- |
| Indexed.lean | HadwigerLean/Hypergraph/Indexed.lean |
| FiniteBernoulli.lean | HadwigerLean/Probability/FiniteBernoulli.lean |
| BackwardPotential.lean | HadwigerLean/Quantitative/BackwardPotential.lean |
| AlmostPerfectMatching.lean | HadwigerLean/Hypergraph/AlmostPerfectMatching.lean |
| MatchingConstants.lean | HadwigerLean/Quantitative/MatchingConstants.lean |
| MatchingApplication.lean | HadwigerLean/Quantitative/MatchingApplication.lean |

The port uses the Lean module system, project-local import paths and the pinned Mathlib tactic and declaration names.
