# Provenance and version scope

This repository presents the complete-geometric-graph reduction, its mathematical supplements, the Lean proof and complexity extension, and supporting reproducibility material. The work was prepared with AI assistance. Mathematical claims, kernel verification, finite computations, and LLM reviews have different scopes and are identified separately.

## Manuscript and supported argument

The public [arXiv manuscript](https://arxiv.org/abs/2610.31719), [theorem statement](theorem.md), [proof guide](proof-guide.md), [effective-reduction supplement](effective-reduction.md), and [formalization statement](formalization.md) describe the supported argument and its verification scope. The manuscript is prepared from the mathematical proof and checked formal interfaces; an earlier unpublished draft served as a reference rather than a publication-ready source.

The supported formal reduction makes these explicit choices:

| Item | Supported version |
|---|---|
| Parameters | \(q=16(n+1)\), \(S=nq\), \(H=2^{4200}(S+1)^{14}\), \(W=H^4\), \(B=H^5\). |
| Local residual crossing cost | At most \(2SW^4\), a conservative replacement for the earlier draft's \(2SW^4/3\). |
| Aggregate error window | \(4(E_-+E_+)<\Delta\), with the decision offset \(\Delta/4\). |
| Selected unary total | \(8SH^{13}\le10SH^{13}\). |
| Canonical phase | The strict inequality \(u+v<1\), including the stated diagonal-tie convention. |
| Output baseline and threshold | Explicit rational finite sums on the actual placement, followed by an integer floor. |
| Coordinate construction | One common radius and a finite fixed-grid insertion algorithm, with explicit binary bounds. |

The parameter cleanup reduces the source replication and growth scale while retaining the conservative local-cost bound. The local error is less than \(\Delta/8\), and the algebraic and unary errors are each less than \(2^{-40}\Delta\). Thus the same \(\Delta/4\) decision offset separates successive integer source values. The resulting point and coordinate-bit envelopes have degrees 140 and 280, respectively.

## Evidence retained for readers

The [Lean source tree](../lean/) contains the mathematical proof, its executable complexity extension, and an explicit aggregate verification entry point. The aggregate covers all retained modules and is not a minimal dependency closure of one theorem. The extension preserves all 127 preceding mathematical modules and all manuscript files. Module names are retained so that theorem names remain traceable. The published package omits unrelated exploratory branches from the proof dependency set.

The [verification summary](../verification/audit/README.md) records source integrity, build/recheck scope, semantic review, and known limitations. The earlier full-workspace replay checked 173 source files; the extended public package has its own manifest and verification record. These two counts refer to different source sets.

The [computational checks](../verification/README.md) provide diagnostics and finite examples. A successful finite script run establishes only its documented checks. In particular, enumerating a simplified core model or testing parameter samples does not construct and independently optimize the complete asymptotic target instance. The public diagnostics use exact integer or rational arithmetic.

## Review provenance

The development and review process used LLM assistance. Different sessions reviewed mathematical sections, interfaces, geometry, and final assembly. The final interface also received a later semantic review by a session that had not authored the proof or the earlier reports. Some component-level reviewers had contributed other components; this limits any unqualified claim of complete independence.

An earlier set of five manuscript reviews used separate calls to the same model. Such calls provide distinct review attempts, not independent human referees or statistically independent error estimates. A subsequent audit identified substantive errors in their aggregate summary, including incorrect construction parameters, an invalid rank-correction formula, reversed geometric signs, and overstated verification claims. Those summary statements are not used as evidence for the theorem. The public account follows the checked source statements and formal interfaces.

The review record supports the precise report that the examined final interfaces and effective-construction argument had no remaining blocking issue identified in those checks. It does not certify a probability of correctness, publication acceptance, or completion of external human peer review. Lean verification and mathematical review remain complementary: one checks formal derivations, while the other examines definitions, external assumptions, and the match to the intended problem.

## Attribution and reuse

The public author is **Myyura**, affiliated with **The Kai Project**. Citation information is maintained in the repository's [citation metadata](../CITATION.cff). Licensing is specified by the repository's license files; this provenance note does not assign a separate license. The external papers are cited for the exact results used in [theorem.md](theorem.md#the-two-external-results), and their authorship is distinct from this repository's authorship.

Historical logs, exploratory notes, and raw review outputs are retained locally under `.local/research/`, preserving their relative directory layout; they are not part of the public proof exposition. Optional submission material is kept under `.local/arxiv/` and build products under `.local/build/`. The whole `.local/` directory is ignored and excluded from public exports. Their omission is an editorial choice to keep the published package focused. It does not turn finite evidence into a theorem or extend the formalization beyond its stated scope.
