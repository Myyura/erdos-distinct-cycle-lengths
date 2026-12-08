# Verification and review record

## Local clarity revision: 26 October 2026

The current manuscript adds a table showing the four unary contributions on a
selected edge, expands two estimates in the continuous stability proof, and
cites McConnell and Spinrad's linear-time permutation-representation algorithm.
The table explicitly assumes the prescribed palette and retains the late-side
constant and rounding-error signs. It does not replace the bounded-error
argument for nonselected edges with an exact cancellation claim.

All **28 mathematical statements**, construction parameters, the Overview and
five figures are unchanged. Both editions remain **34 pages**, now with **two
tables**. All **235 Lean verification inputs** still match the current
852.852-second, 229-source run described below; no new full Lean run was
performed. A separate subagent checked the changed formulas, assumptions and
existing Lean interfaces, and independently queried the axioms of ten relevant
declarations. It reported **PASS within this local scope**, with only the three
standard axioms. This does not constitute a new audit of the whole proof or
human peer review. The [version record](verification-history.json) binds this
checkpoint to the sources, PDFs and local review evidence.

The complexity-extension and earlier manuscript records below describe their
respective historical source sets; their unchanged-paper statements apply to
those earlier checkpoints.

## Complexity formalization extension: 26 October 2026

The extension adds executable Boolean-word/list algorithms for the reduction,
stage-specific raw intermediate-width bounds, polynomial total execution and
output-data bounds, binary integerization, and a finite operational target
verifier. Its primary resource declaration is
`Q4.Candidate.BitReduction.integer_reduction_polynomial`; separate checked
correctness declarations connect the computed outputs to the original complete,
freely coloured graph and the same threshold. The [scope statement](../../docs/formalization.md)
lists the exact interfaces.

A fresh build and individual re-elaboration of **229 Lean source files** passed
with Lean 4.34.1 in **852.852 seconds**. The [summary](../../lean/verification-summary.json)
records **232 successful commands**, **1740 axiom queries covering 1726 distinct
declarations**, and all **14 mandatory declaration checks**. Every reported axiom
belongs to `propext`, `Classical.choice`, or `Quot.sound`. The five pre-existing
linter warnings remain; no new warning location was introduced. All 235 input
hashes remained unchanged throughout the run.

An independent subagent uninvolved in implementation returned **PASS within the
stated input and cost-model scope**, after reviewing the final interfaces and
independently checking every command log, input hash and queried declaration.
The earlier issues concerning input-length scanning, actual field generation,
raw arithmetic and full-pipeline resource composition were resolved. The review
does not re-audit the entire old proof or constitute human peer review. Its
[public account](new-manuscript-review.md#complexity-extension-review-26-october-2026)
and [version record](verification-history.json) identify the evidence.

The reduction accepts a validated nonempty source permutation table and an
arbitrary signed word threshold. Generic standard-machine compilation, flat
binary-string parsing, a total reduction on empty/invalid source strings, and a
separate whole-program trace maximum-word-length theorem are not claimed. The
target operational verifier itself covers arbitrary target word inputs.

The original **127 mathematical modules**, all **19 paper files**, and the
recorded arXiv upload artifacts are unchanged. The paper was not rebuilt. The
four existing finite diagnostic suites also passed; they are not full instances
of the asymptotic reduction. The following manuscript and parameter checkpoints
are retained as historical records of their respective source sets.

## Threshold-decision wording correction: 26 October 2026

The introduction now explicitly assigns NP-completeness to the threshold
decision version, and NP-hardness to exact minimization. This is a one-sentence
correction. All 28 mathematical statements, 27 proofs, and 134 Lean verification
inputs are unchanged. Both editions remain 34 pages; only page 1 has changed
text, and its rendering was inspected. The [version record](verification-history.json)
binds the updated source and PDFs.


## Literature and prose revision: 26 October 2026

The latest revision audits all 28 mathematical environments against primary
literature. Two repeated subproofs are replaced by citations: independent-blowup
MaxCut invariance and the unconditional optimum of the convex six-point drawing.
Standard double-chain geometry and the one-dimensional norm inequality receive
explicit attribution. The quantitative stability, program geometry, and full
completion-cost proofs remain. A failure to locate a matching result is not a
certification of novelty.

All 28 statements and 141 displayed formula blocks are byte-identical to the
preceding manuscript. All 27 proof environments remain; 11 have prose or
citation changes. The Overview, five figures, parameter definitions, 128 Lean
sources and six other verification inputs are unchanged. The current source
bytes remain bound to the existing 383.203-second Lean run; no new full Lean
build is claimed. See the [literature revision review](new-manuscript-review.md#literature-and-prose-review-26-october-2026)
and [version record](verification-history.json).

A fresh independent subagent passed the citation and prose audit, reconstructed
the six-point example by exact enumeration, and checked the final PDF footnote
and six affected pages. Both editions have 34 pages, with no compiler warnings
and all fonts embedded. Both source archives reproduce the corresponding PDF
text and all rendered page pixels in separate offline compilations.

## Abstract and Overview checkpoint: 26 October 2026

This earlier local edit clarifies the source-cut encoding before explaining
completion costs in the abstract and Section 2. Figure 1 now separates the
expansion of one source vertex into complete bundles from the crossing relation
between source classes. The parameter subsection, all 28 mathematical
environments, all 27 proofs and all 134 Lean verification inputs are unchanged.
A fresh independent subagent reviewed the text and schematic against the formal
proof interfaces, inspected final pages 1 and 3--6, and verified the unchanged
Lean/log bindings. No new full Lean build was performed. Both editions remain
34 pages and both source archives reproduce their final PDFs offline.
See the [exposition review](new-manuscript-review.md#abstract-and-overview-review-26-october-2026)
and [version record](verification-history.json).

## Second-review corrections checkpoint: 26 October 2026

The overview now distinguishes crossing-pair counts from same-colour costs and
limits palette forcing to the canonical-fan conditional problem. The five
figures clarify their object mappings, geometric conditions and cost directions;
in particular, Figure 5 separates the lower bound from restoration of the
deleted edge class in the upper bound. The proof structure and 34-page length
are preserved.

All 28 mathematical environments, 27 proof environments, 128 Lean sources and
six other verification inputs are byte-identical to the parameter-cleanup
baseline. A fresh independent subagent reviewed the revised exposition and
figures, checked source/PDF bindings, and reparsed all 131 existing command logs.
The existing 383.203-second Lean run remains applicable; **no new full Lean build
was performed for this local revision**. All 108 labels remain and 138 references
resolve. Both source packages reproduce their final PDFs offline. See the
[local-corrections review](new-manuscript-review.md#second-review-local-corrections-26-october-2026)
and [version record](verification-history.json) for scope and hashes.

The following parameter-cleanup sections describe the preceding checkpoint;
its parameters remain current, while its verification counts describe that
earlier source set.

## Parameter-cleanup checkpoint: 26 October 2026

The current manuscript and Lean construction use `q = 16(n+1)`, `S = nq`,
`H = 2^4200(S+1)^14`, `W = H^4`, and `B = H^5`. The total error satisfies
`4(E_minus + E_plus) < Delta`, with the same decision offset `Delta/4`.
The source envelope is `F(n) = 2^4270(n+1)^28`; the point and coordinate-bit
budgets are `3F(n)^5` and `2^17 F(n)^10`, of degrees 140 and 280.
The earlier choices `q = 2^20(n+1)`, `H = 2^20000(S+1)^40`, and the
`2^18` error-window multiplier are historical.

All **128 Lean source files passed** a fresh build and individual re-elaboration
with Lean 4.34.1 in 383.203 seconds. The [historical record](verification-history.json)
retains 131 successful commands and **883 axiom queries covering 882 distinct
declarations**. Queried dependencies, including those of the final theorem,
contain only `propext`, `Classical.choice`, and `Quot.sound`. Five existing
nonfatal linter warnings remain. No proof holes or custom axioms were introduced.

Eight of the 127 dependency modules were revised; the other 119, and the explicit
aggregate entry point, retain their previous bytes. All declaration names are
preserved. [The source manifest](../../lean/source-manifest.json) distinguishes the
current `sha256` from `original_sha256`; the historical Lean project was not
modified. The verifier always checks current source bytes. Its optional historical
comparison checks the separate original digests. Eight isolated regression
cases, including altered current/original sources, a missing or extra file,
and a custom axiom, passed. The full run confirms that source, configuration,
manifest and verifier bytes stayed unchanged throughout verification.

## Reproduction and logs

Follow [the Lean instructions](../../lean/README.md), then run from the paper directory:

```sh
python3 verification/tools/repository.py check
python3 verification/run_checks.py
python3 lean/verify.py
```

The default verifier writes logs under the ignored `lean/build/verification/`
path and does not replace the published summary. In the maintained workspace,
`lean/build` and `lean/.lake` are compatibility symlinks into `.local/build/lean/`.
The public checkout does not depend on that workspace or its historical sources.

The [compressed transcript](lean-verification.log.gz) contains all 232 current
command logs in summary order, each identified by SHA256. Every individual log
was checked against the summary before concatenation. The verifier sanitizes
machine paths before hashing. The [history record](verification-history.json)
retains hashes and details of earlier runs separately from the current run.
Pinned external dependency caches were reused; all of mathlib was not rebuilt.

The four [exact finite diagnostic suites](../README.md) passed.
The parameter suite uses the new scales at five source sizes and checks geometry,
catalogue, freezing, error-window and source-envelope inequalities. The other
three suites have unchanged results. Finite diagnostics do not replace the
universal mathematical and Lean proofs or materialize the asymptotic instances.

## Parameter-cleanup comparison and formalization scope

The cleanup preserves all 28 definition/theorem/lemma/proposition/corollary
environments and all 27 proof environments. Twenty-seven statement bodies are
byte-identical; the quantitative-reduction statement replaces the old narrow
window by the sufficient strict quarter window. Twenty-five proof bodies are
byte-identical; the program-count and quantitative-reduction proofs use the new
scales. All 108 labels and 137 references resolve. The five figures are unchanged.
The paper describes the parameter roles and error budget without adding a
verification-process section; the Introduction retains the repository link and
one sentence acknowledging GPT 6 astra assistance.

At that checkpoint, the final Lean declaration was
`Q4.Candidate.ConstructedReduction.constructed_maxcut_instance`.
It constructs one complete rational drawing with all edge colours free, legal
geometry, coordinate certificates, polynomial point/coordinate budgets, and the
two-way integer threshold equivalence to represented permutation-graph MaxCut.
Its hypotheses were not enlarged by the cleanup.

The known convex complete-graph optimum remains an explicit mathematical
hypothesis. At that checkpoint, source NP-hardness, deterministic machine-time
complexity, NP membership, common-denominator integer scaling and the separate
target-threshold bit bound were supplied by the written argument and cited
literature. The subsequent complexity extension and its remaining model
boundaries are described in the [current formalization statement](../../docs/formalization.md).
Lean verification trusts the kernel/runtime, pinned dependencies and host
execution environment. It is complemented by semantic review of the connection
to the intended problem.

A separate LLM subagent, started without the authors' derivation history and
uninvolved in parameter selection or implementation, completed an independent
review of the final change. It checked all 28 environments, the altered Lean
statements and actual construction interfaces, all 131 raw command logs and
source/PDF hashes. No issue requiring correction remained. Its precise scope
and hash are recorded in the [parameter-review checkpoint](new-manuscript-review.md#parameter-cleanup-review-26-october-2026).

## PDF and package checks

Both current manuscript editions compile to 34 pages with unchanged font size
and margins, no unresolved references and no overfull or underfull boxes. All
pages were rendered and visually overviewed; the abstract and entire Overview
on pages 1 and 3--6 were inspected in detail. All 24 font programs are
embedded and every page has extractable text. The local submission cover was
inspected separately; pages 2--34 have identical rendered pixels across editions.
Current source/PDF hashes are bound by the build report and release manifest.

Both 16-member source archives were independently unpacked and compiled offline.
Each reproduced its final edition's 34 pages, extracted text and every rendered
page pixel. Rebuilt PDF file hashes may differ because of build metadata.

Public export writes `github.zip` and `public-source.tar.gz` under the ignored
`.local/build/releases/` directory. It checks every member against its input and
excludes Git history, dependency caches, historical drafts and optional local
submission material. No upload or submission is part of the current revision.

## Earlier checkpoints

The 22 October public run checked 128 files in 390.112 seconds, at which point
all 127 dependency modules were byte-identical to the historical project. An
earlier full-workspace replay checked 173 files; these are different source
sets. Those records and hashes remain in [the history](verification-history.json).

The earlier 26 October JGT revision reorganized the exposition, added five
figures, clarified the rank-program small-scale quantifiers and corrected the
one-based recipe to `theta_j = (j-1)T`. Its 128-file Lean replay passed in
375.782 seconds without changing Lean sources. Its public PDF hash was
`fe210aa090bc0182d315180f5fac43c227a4dc0228f2bb49caf043ec0221b868`.
That PDF and its old parameters are superseded by the current cleanup; its
review remains a historical checkpoint in [the review record](new-manuscript-review.md).
The old verification section is retained verbatim, explicitly marked historical,
in [the manuscript version notes](../../paper/formalization-notes.md).

LLM review is not human journal peer review and does not establish a numerical
probability of correctness or journal acceptance. These records describe local
checks, not a new remote CI run.
