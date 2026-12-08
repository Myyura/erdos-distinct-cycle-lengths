# Lean formalization

The Lean development proves the new mathematical construction through its final complete-graph threshold theorem. It uses Lean 4.34.1 and mathlib at revision `d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`). The [toolchain file](../lean/lean-toolchain) and [dependency manifest](../lean/lake-manifest.json) pin the environment.

The public source tree is [lean/](../lean/). Its retained module names include `Q4.Candidate`; this is a stable namespace, not a claim that every informal statement in the earlier manuscript has been formalized verbatim. The [proof guide](proof-guide.md) maps the mathematical obligations to modules.

The coverage described here and in the current [source manifest](../lean/source-manifest.json)
includes the complexity extension. The unchanged [paper version notes](../paper/formalization-notes.md)
describe the earlier frozen manuscript package; their list of then-unformalized
items is historical and does not override this current scope statement.

## Original mathematical declaration

The unchanged mathematical theorem is in [ConstructedReduction.lean](../lean/Q4/Candidate/ConstructedReduction.lean):

```lean
Q4.Candidate.ConstructedReduction.constructed_maxcut_instance
```

Its inputs are \(n\ge1\), `pi : Equiv.Perm (Fin n)`, an arbitrary integer source threshold, and

```lean
hconvex : ∀ m, ConvexOptimum m (knownZ m)
```

Its conclusion produces one `N`, one coordinate function `Fin N → Point`, and one integer threshold. On these same coordinates it proves:

- injectivity and absence of collinear triples;
- the stated polynomial point bound;
- binary numerator/denominator certificates for every rational coordinate;
- equivalence between a colouring of **all** standard complete-graph edges with at most the target number of monochromatic proper-crossing pairs and a source cut of at least the source threshold.

The final declaration does not assume a program placement, palette precolouring, catalogue bound, source optimum, geometric realization, error gap, or unknown background optimum. Those ingredients are constructed or proved in its dependencies. It obtains its placement once and uses it for the energy, geometry, encoding, and threshold.

## Executable complexity interfaces

The extension's primary resource declaration is `Q4.Candidate.BitReduction.integer_reduction_polynomial`. Its reduction input is an
explicit validated nonempty permutation table and an arbitrary signed integer
threshold. The implementation uses Boolean words and finite lists for binary
arithmetic, table access, program-copy generation, the common radius, fixed-grid
insertion, complete baseline, threshold and integer-coordinate conversion.
The explicit verification aggregate imports every retained source; it is not a
minimal dependency closure of a single theorem.

| Obligation | Checked interface |
|---|---|
| Same decoded output and full rational/integer threshold equivalence | `BitReduction.run_decode`, `BitReduction.run_correct`, `BitReduction.run_integer_correct` |
| Whole rational pipeline execution and raw output widths | `BitReduction.run_source_resources` |
| One fixed polynomial for integer pipeline execution and output data | `BitReduction.integer_reduction_polynomial` |
| Deterministic output and threshold magnitude/bit bound | `EffectiveReduction.deterministic_reduction` |
| Validated explicit source and integer output correctness | `EncodedReduction.deterministic_integer_reduction` |
| Actual baseline and threshold bit computation | `ConstructionBitThreshold.run_decode`, `ConstructionBitThreshold.run_resources` |
| Binary denominator clearing and output/resource bounds | `IntegerCoordinateBits.integerize_resources` |
| Same threshold for all free colourings after integerization | `IntegerCoordinateBits.integerOutputCoordinates_threshold` |
| Correctness and bound for every operational execution | `DecisionVerifier.Program.Operational.every_execution_correct_and_bounded` |
| Polynomially bounded accepting certificate iff | `DecisionVerifier.Program.Operational.q4_operational_certificate` |

Names in this table have the prefix `Q4.Candidate.`. The [verification summary](../lean/verification-summary.json)
records the primary declaration and explicit list of required axiom checks.

The primary resource theorem supplies one ordinary polynomial bounding execution,
point count, each integer coordinate word, the signed threshold word and the
whole output-data measure, evaluated at `x.n + k.width + 2`. Here `k.width`
counts both actual positive and negative words in the `SignedWord` input,
including any leading zeroes. The semantic
`run_correct` and `run_integer_correct` theorems separately supply legal geometry
and the full free-colouring threshold equivalence for these computed outputs.
The size measure counts word payloads and fixed sign/separator allowances; it is
not itself a serializer theorem.

The intermediate-size proofs concern the actual unnormalized rational words
carried by each stage. They do not provide a separate whole-program execution
trace with a maximum-word-length theorem. A small reduced output representation is not treated
as a bound on raw intermediate storage. Integerization computes a positive
common denominator using word multiplication and division. It preserves every
proper crossing, each freely coloured complete-graph objective and the same
integer threshold.

The target verifier has finite `IntExpr`, `BoolExpr` and `Code` syntax and explicit
operational rules for arithmetic, reads, scans and loops. A length scan supplies
the cached loop bound and is included in the cost. Every operational derivation
agrees with the executable interpreter, including its step count. On every
`WordInput`, the bounded-certificate theorem gives a quadratic certificate bound
and degree-16 execution bound in the input length. Arbitrary certificates also
have a degree-8 bound in total input/certificate length. The checker rejects zero
denominators, duplicate or collinear points and malformed certificates; it is
not restricted to instances produced by the reduction.

## Meaning of the external certificate

[ConvexBackground](../lean/Q4/Candidate/ConvexBackground.lean) defines `ConvexOptimum m z` as a minimum witness for the all-chord monochromatic alternation objective: a lower bound for every colouring and an attaining colouring. The externally supplied value is the explicit rational formula `knownZ m`.

The [known two-page theorem](theorem.md#the-two-external-results) supplies this certificate through endpoint alternation. The formal development proves its transfer to the actual frame and dummy geometry. It does not reprove the literature theorem. The certificate is an explicit proposition argument; the source files do not introduce it as a custom axiom. The cited theorem states positive orders; `ExternalConvexInterface.all_orders_of_positive` supplies the trivial zero-order extension locally.

The source MaxCut NP-completeness theorem is used outside Lean to infer hardness from the threshold equivalence. These are the two external results not reproved in the Lean development; only the convex optimum appears as a parameter of the final Lean theorem.

The manuscript also cites established ingredients whose proofs remain in the formal development. In particular, the literature revision attributes independent-blowup MaxCut invariance to Borgs et al. and the one-dimensional norm bound to Croce and Dacorogna. These citations do not introduce additional Lean assumptions. The quantitative threshold estimate, geometric identification of the blowup, and complete-graph cost analysis remain proved explicitly.

## Definition and quantifier checks

| Interface | What it means |
|---|---|
| `CompleteDrawing.Inner N` | Every unordered vertex pair, represented once with increasing endpoints. |
| `ConvexSeparation.ProperCross` | Two strict opposite-side orientation tests on rational coordinates. |
| `CompleteInput.plainPairs` | Actual crossing edge pairs, counted once each. |
| `CompleteInput.edgeEquiv` | Bijection from all internal endpoint classes to the standard complete edge set. |
| `CompleteInput.energy_transport` | Equality of internal and standard complete-graph objectives. |
| `CompleteInput.decision_transport` | Both existential directions over all unrestricted edge colourings. |
| `SourceSelectedEdges.sourcePairs` | The source permutation's inversion edges, not its complement. |
| `SourceCutBridge.permutation_threshold` | Integer equivalence between minimum monochromatic source edges and a MaxCut threshold. |

The internal five edge classes include all six endpoint types. In particular, original–program and program–program edges are both included in class `Y`. The target counts pairs of properly crossing edges rather than distinct geometric crossing locations.

## Verification and trust boundary

Use the [public verification instructions](../lean/README.md) and [verification script](../lean/verify.py). The explicit source manifest is checked against the source tree; the aggregate entry point imports the retained modules. Verification scans for proof holes and custom axioms, builds the project, rechecks the listed files, and reports theorem axiom dependencies. A default build alone is not the documented coverage check.

The preserved full-workspace verification checked 173 source files, including 123 `Candidate` modules. A later replay rebuilt those 173 project modules from a source-only copy without reusing project `.olean` files, and rechecked every file successfully. That historical count describes the larger workspace. The extended public package has an explicit aggregate covering 229 checked sources, including the unchanged 127-module mathematical core and 101 new modules. Its own manifest and verification records determine the current source set and checks. See the [verification summary](../verification/audit/README.md) for the packaged replay status.

The recorded theorem dependencies were limited to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, `sorryAx`, or custom axiom was accepted in the checked project sources. This is a statement about the checked proof dependencies, not a claim that hypotheses of theorems disappear. In particular, `hconvex` remains an explicit hypothesis.

The source-only replay reused the installed, pinned external dependency caches. It did not independently rebuild all of mathlib or audit the compiler binaries. The normal trust boundary includes Lean's kernel and implementation, its standard foundations, and imported library results and artifacts. Source scans and axiom listings complement semantic review; they do not by themselves establish that a theorem expresses the intended research question.

The preceding mathematical-core run had five distinct nonfatal linter locations: two unused-variable notices in `AlternatingTriples`, two tactic-simplification notices in `RankGap`, and one in `ReductionGap`. They were retained in the verification record.

## What is outside the formalization

The formal resource statements use the specified Boolean-word/list model. They
do not include generic compilation to a selected standard Turing/register
machine, arbitrary flat-bitstream parsing, or definitions of NP, NP-hardness and
many-one reductions in such a standard machine library. The source interface
is a validated nonempty permutation table; the target verifier covers arbitrary
word inputs. These are explicit model boundaries, not missing correctness or
polynomial execution proofs for the concrete checker.

The two literature results remain external: represented permutation-graph
MaxCut NP-completeness and the convex complete-graph two-page optimum. Only the
latter is a hypothesis of the Lean reduction. Their exact correspondence is
recorded in [theorem.md](theorem.md#the-two-external-results). The written
[effective-reduction supplement](effective-reduction.md) explains the usual
bit-model complexity conclusion.

The current parameters are \(q=16(n+1)\), \(S=nq\), \(H=2^{4200}(S+1)^{14}\), \(W=H^4\), and \(B=H^5\). The error accounting retains \(2SW^4\) for local costs and uses \(4(E_-+E_+)<\Delta\). The point and coordinate-bit envelopes are \(N\le3F(n)^5\) and \(L\le2^{17}F(n)^{10}\), where \(F(n)=2^{4270}(n+1)^{28}\). The strict \(u+v<1\) phase convention, actual program catalogue, all-edge objective, common baseline, and final threshold are retained.

Review was AI-assisted, including separate LLM examinations of interfaces and proof components. Those reviews are not external human peer review and do not replace the proofs or kernel checks. [Provenance](provenance.md).
