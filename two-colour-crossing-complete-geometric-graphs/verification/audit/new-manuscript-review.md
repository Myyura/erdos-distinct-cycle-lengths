# Independent review record

## Complexity extension review: 26 October 2026

Status: **PASS within the validated-source and Boolean-word/list cost-model
scope below.** The reviewer was a separate subagent that did not implement the
extension. It reviewed the frozen interfaces and independently bound the full
verification record. No unresolved high-priority issue remained within that
scope. This is LLM-assisted review, not human peer review or a new independent
proof of all 127 earlier mathematical modules.

The checked pipeline takes a legal, explicit, nonempty permutation table and an
arbitrary `SignedWord` threshold, computes the rational drawing and threshold,
and performs binary integerization. `BitReduction.run_decode`, `run_correct`
and `run_integer_correct` connect those outputs to the same complete graph with
every edge colour free. `integer_reduction_polynomial` supplies one fixed
polynomial for total execution, point count, coordinate words, signed threshold
and total output-data size. Its argument is `n + k.width + 2`, with both actual
signed-input words and leading zeroes counted. The intermediate raw-width
invariants are proved stage by stage; reduced output sizes are not substituted
for those invariants.

The target verifier covers every `WordInput`, including malformed geometry,
zero denominators, empty point lists and negative thresholds. It has finite
program syntax, deterministic operational rules, polynomial certificate and
execution bounds, and a bounded-certificate equivalence with the target
language. The preliminary review's input-length scan, generated-field and
pipeline-composition issues have been repaired and rechecked in the frozen
source. The reviewer also executed small verifier and integerization examples.

The final independent binding checked all **232 command logs**, **235 current
input hashes**, the exact **229-source** set, **1740 axiom queries for 1726
distinct declarations**, and all **14 mandatory declarations**. Every command
exited successfully; each reported axiom is among `propext`, `Classical.choice`
and `Quot.sound`. The five linter warnings are inherited from the old core.
All 153 protected file hashes matched: 127 mathematical modules, 19 paper files
and seven recorded arXiv artifacts. The paper file set was unchanged.

The source-bound run took 852.852 seconds. Its [summary](../../lean/verification-summary.json)
has SHA256 `6fb9bf0c3e3cc545504c0a49e32481744d300aff6441f928aff2b33d80bc8205`.
The full private review, including superseded intermediate findings, has SHA256
`c2115d92c485f26ac50e782e52553df0e8beafac2850df54fa824f012a5e1778`.
The [version record](verification-history.json) preserves these bindings and the
preceding public verification record.

Remaining boundaries are explicit: no generic compilation to a selected
standard Turing/register machine, no parser or total reduction on arbitrary
flat empty/invalid source strings, and no separate whole-program state-trace
maximum-word-length theorem. The formal result is not stated in an existing
standard TM complexity-class library. The two cited literature inputs remain
represented permutation-graph MaxCut NP-completeness and the positive-order
convex two-page optimum; zero order is proved locally. The audit did not run
the enormous full asymptotic reduction instances or rebuild all of mathlib.

## Rewritten-manuscript review: 22 October 2026

Date: 2026-10-22.

Status: **PASS within the stated scope of this independent LLM-assisted
mathematical review.** All chapters and their final revisions listed below have
been read; no unresolved substantive mathematical issue was identified. This
status is a review result, not a substitute for mathematical proof or human peer
review, and applies to the mathematical source versions recorded below.

The reviewer did not write the new manuscript chapters or the underlying Lean
proofs. The reviewer prepared the public Lean dependency closure and verification
scripts, so verification-packaging claims are not an independent audit of that
reviewer's own software. The mathematical review below is an independent
LLM-assisted reading of the new prose against the actual definitions and final
Lean statement. It is not human peer review, and a successful Lean build is not
treated as proof that a differently worded manuscript statement is correct.

## Material examined

- `paper/tex/sections/introduction.tex`, `formalization.tex`, and `completion.tex`.
- The complete continuous/discrete stability and probe-freezing chapter.
- The complete source-core and final decision-reduction chapters.
- The complete geometry chapter, including the revised explicit common scales,
  determinant estimates, finite perturbation radius and deterministic grid search.
- `paper/tex/main.tex` and `references.bib`.
- Relevant retained Lean declarations, including `ConstructedReduction`,
  `CandidateSize`, `ConvexBackground`, `GlobalGeometryScales`, `MacroLayout`,
  `OrdinaryNonincident`, and the actual rank and original-vertex definitions.
- The external-theorem and effective-construction scope, checked against the
  local primary-source PDFs: Ábrego et al., Theorem 7 (PDF page 11), and the
  permutation-graph MaxCut paper, Theorem 1 (PDF page 2) and its explicit
  permutation-model construction in Section 4 (PDF page 8). The source
  NP-completeness theorem is used as an external result, not reproved here.

No old exploratory branch was reclassified, and no Lean proof source was edited
or recompiled for this manuscript review.

## Checked mathematical interfaces

**Problem, complexity and encoding.** The problem has fixed rational coordinates,
general position, the full unweighted complete graph and free colours on every
edge. Proper crossing pairs, including pairs sharing a geometric intersection
location, are counted separately. The NP certificate has one bit per edge; exact
orientation tests and legality checks have polynomial bit complexity. Clearing
all denominators by one positive product preserves every orientation sign and
has polynomial output bit length. The represented permutation-graph MaxCut
source is used only for its decision threshold, not for a stronger optimal
extension claim. The convex two-page result supplies the explicitly stated
`ConvexOptimum` hypothesis, including its lower bound and attainment parts.

**Formalization statement.** The final theorem quantifies over every `n ≥ 1`,
permutation and integer source threshold, and uses one common coordinate
witness for injectivity, general position, the rational numerator/denominator
budget and the free complete-edge threshold equivalence. The manuscript's
`3 Hhat^5` point bound and `2^17 Hhat^10` coordinate certificate exponent match
the actual declaration. The prose distinguishes these statements from source
NP-hardness, machine-time, NP membership and the separately proved target
threshold bit bound.

**Continuous stability.** The alternation-deficit identity has the correct
factor eight. The positive/negative triple argument proves the claimed threshold
approximation. The comparison-energy decomposition has nonnegative slice
deficits. The distributional mixed-derivative identity, interior box estimate,
diagonal Poincaré estimate and rounding do not require an unproved measurable
selection or a positive lower bound on diagonal lengths. The two half-threshold
variance argument, mean correction and all displayed exponent/constant estimates
give the stated two-phase result, including zero excess.

**Finite grid and freezing.** Cell discrepancies, canonical field estimates and
the bootstrap give the stated bound for every actual minimizer. The degree
estimate is applied only to strip vertices; corner vertices enter through their
cardinality, avoiding an invalid small-degree assertion. The exact simultaneous
flip correction gives the lower bound for an arbitrary localized support and
arbitrary unary costs. The prescribed-phase upper witness is explicit. Probe
freezing keeps the same grid and counts probe–probe neighbours in the outside
degree, so sequential recolouring does not omit their costs. The later lower
bound correctly uses localized support rather than claiming the frozen grid is
still a conditional minimizer.

**Geometric realization and bit complexity.** The revised macro mesh, including
`-1/4 + v/(2(D_m+1))` for dummy vertices, matches the actual Lean formulas. With
`eta` the capped minimum positive macro separation, the manuscript uses
`mu = eta^2/(10000(W+1))` and `tau = mu eta^2/(1000(B+1))`. The common-scale
inequalities, ordinary parent and nonparent ray tests, rank endpoint gap and
support-line displacement estimates were checked by expansion. In particular,
the ordinary parent determinant margin dominates its clone perturbation; rank
steering is bounded by `tau/50`; and the nonincident support tests retain strict
sign margins under the stated constants. Both endpoint tests needed for proper
crossings are accounted for. The double-chain cap and the right-cap separation
justify the exclusions involving nonfans and same-chain edges.

The finite radius uses the actual prototype set and the minima for orientation,
cap and height margins. Each coordinate moves by less than half that radius,
which preserves the strict height bound as well as the signed tests. The grid
size `m = N^2 + N + 2` gives more candidate points than all existing forbidden
lines and used points can exclude. A single radius is computed from rational
prototype data before placement, avoiding recursive denominator growth. The
resulting polynomial operation count and bit-length argument therefore cover
the actual deterministic construction. Tests that were zero at a prototype are
not silently treated as preserved signs; the required noncrossings use a
strict same-side endpoint or ray test.

**Core and source.** Successive uniformization of independent source classes is
nonincreasing and leaves earlier classes uniform. The late negative-prefix rank
correction retains its initial constant. Palette forcing is claimed only inside
the frozen core optimization, and its single-flip comparison includes arbitrary
remaining core colours. The dummy contribution is colour-independent except for
its known convex internal optimum. Deleting the enumerated local constraints
leaves independent short-edge unaries and the intended source blowup; restoring
them costs at most `2 S W^4`. One compatible core colouring supplies the upper
bound. The baseline contains only explicit counts and two-value unary minima.

**Complete graph and final threshold.** The argument starts with the graph with
the `Y` class deleted, includes fan–fan costs in the common background, and pays
for every deleted constraint through `R_Y`. Its lower and upper constructions
use the same final drawing. The parameter exponents and numerical error budget
give `2^18 (E_- + E_+) < Delta`. Source integrality, the quarter-signal margin
and the floor give both decision directions for arbitrary integer thresholds.
The negative-threshold branch is handled correctly rather than clipped to zero.
The stated polynomial threshold-bit bound is safely looser than the finite
counting estimates.

**Completion appendix.** The two proposed colourings were checked independently
with exact integer determinants. Their monochromatic crossing lists are exactly
`(02,15),(03,14),(24,35)` and `(02,13),(04,35),(14,25)`, respectively. The six
convex five-point subsets give the lower bound three by double counting. The
conditional added-edge contributions two and three therefore follow without
assuming an unproved optimum certificate.

## Findings and disposition

1. The initial aggregate TeX file omitted the completion appendix despite two
   references to it. The final `main.tex` includes it after `\appendix`.
   **Closed after read-back.**
2. In the slice-error estimate, a strict inequality with both sides zero at
   `epsilon = 0` was replaced by a non-strict inequality. This was a boundary-case
   wording error, not a failure of the positive-scale argument.
   **Closed after read-back.**
3. The first realization text used successive dyadic choices and a dummy mesh
   different from the exact Lean coordinates. The final revision uses the actual
   `macroSpacing`, `programScale` and `cloneScale` formulas and the actual dummy
   mesh. Its quantitative interface estimates and finite-radius argument have
   been independently read and checked. **Closed.**
4. The initial chapters used `N` for both target points and comparison-grid
   vertices. The integrated chapters now use `N` for target points and `N_g`
   for comparison-grid vertices, with the separate local grid notation declared
   in the stability chapter. **Closed after read-back.**

No unresolved substantive mathematical error was identified. A source-level
label/reference/citation scan found no duplicate labels, undefined references
or undefined citations. PDF compilation and visual layout review are separate
checks performed by the root task; they are not inferred from this mathematical
review.

The external convex optimum theorem and represented permutation-graph MaxCut
NP-completeness theorem remain explicit mathematical trust boundaries. The
manuscript's polynomial-time implementation, NP membership, threshold encoding
and integer-coordinate scaling are prose proofs; the final Lean theorem does
not by itself formalize machine complexity classes. This review does not
upgrade those claims to Lean-checked statements.

## Reviewed source versions

The table below identifies the mathematical sections and bibliography at the original review. Subsequent editorial revisions are recorded separately below. The public edition subsequently changed the author and affiliation metadata in `main.tex` to Myyura and The Kai Project. This metadata-only revision changes the aggregate source hash, without extending the mathematical review to new mathematics. The current `main.tex` bytes are bound by the release manifest; the earlier aggregate-file hash is not presented as the current public version.

| File | SHA-256 |
| --- | --- |
| `paper/tex/sections/completion.tex` | `acae2c4e74fd02a82d09c641bcd6cc3a01fd53357bed570e12e01135e4147a86` |
| `paper/tex/sections/core.tex` | `0175a7f0bb37b04e5d5f1fb410c1afaf945fce3d40d2cf578e04c7fe859376cb` |
| `paper/tex/sections/formalization.tex` | `80eda14f3f90fe3e5ff137c971584529a4dcf522baa8a1bb6134224c3be09cb8` |
| `paper/tex/sections/geometry.tex` | `1d4ede30f6563e889dc451881d874fe32c398bd86fb55072a428069c8d46b74f` |
| `paper/tex/sections/introduction.tex` | `43ceb2877738462f6bbb95a3e9749e3969b7b74fb0d8979944453950198b876d` |
| `paper/tex/sections/reduction.tex` | `df6094467495996206bd6f73bb5167ad36d950d8c52fe50a7b0dbbec048eca59` |
| `paper/tex/sections/stability.tex` | `78610f0684c115aa057223fb55d5715b3c3bc427fe05d620ae990a3ad4aaa26e` |
| `paper/tex/references.bib` | `f2bd9f8733c83f9cd04def388a453719ba3a4781bc3a293d19faaee8860bfc7e` |

Public metadata revision (22 October 2026): only the author/affiliation rendering and PDF author metadata changed. At that metadata-only checkpoint, the mathematical sections and bibliography matched the hashes above. Source hashes at that metadata revision:

- `paper/tex/main.tex`: `4892ab669f37e9eda6b725545d73125604d1c9585e753c00a794b194a1c9d78f`.
- `paper/tex/metadata.tex`: `ed01eb9df3ac70ad87fe9f8e115f1485329eaf01e4826da85f93512b94e26111`.

## Title revision (22 October 2026)

The title now reads **Two-colour crossing minimization in complete geometric graphs is NP-hard**. This wording describes the optimization problem; the abstract and theorem continue to state NP-completeness of its threshold decision version. Only the displayed title and PDF title metadata in `main.tex` changed in this revision. The abstract, mathematical chapters, bibliography and author metadata are unchanged. This editorial change does not extend the mathematical review above.

`paper/tex/main.tex` SHA-256 at the title-only checkpoint: `bf5f9e1ee182c1a0e937d5fd17b7e2d9e02826dec642f33d70699bf3ab183ca5`.


## Abstract, literature and prose revision (22 October 2026)

The abstract now states the problem, hardness result and reduction idea without
mentioning Lean. The introduction includes the repository link and a short
formalization statement; Section 6 retains the final theorem, its external
convex-optimum hypothesis, the arguments outside Lean, and the verification
trust boundary. The detailed module index remains in the repository's proof
guide. The AI-use disclosure is retained.

The bibliography now contains 12 references. The introduction traces the open
question through the 2019 workshop, the 2019 paper, the 2021 Dagstuhl report and
GGWeek 2022. It distinguishes general segment hardness, fixed-order two-page
hardness, the convex complete-graph formula, extremal coloured-crossing bounds,
random-point expectations and dense MaxCut approximation. Pinpoint citations
and publication metadata were checked against primary sources and the retained
literature checks; the full-version appendix is identified explicitly. Some
publisher full texts were unavailable, and the 2018 abstract and 2022 booklet
checks reused earlier same-day primary-source evidence after fresh retrievals
timed out. This is a bounded reference audit, not an exhaustive priority claim.

Separate LLM-assisted literature and prose reviews found no unresolved
substantive issue in these revisions. The prose review covered every changed
section and checked that the mathematical qualifications remained intact.
The root comparison also found the same 1,016 inline and displayed mathematical
expressions, in the same order, across the five technical proof/appendix files.
This comparison supplements the prose review; it is not a new proof of those
statements. Lean sources, dependencies and computational programs are unchanged.
No new full Lean run or finite-experiment run was needed for this editorial
revision; the source-manifest/import audit passed.

Both editions compile to 34 pages. The public PDF was rendered in full for a
layout overview, with detailed inspection of the repository-link, formalization
and bibliography pages. The local submission cover was also inspected; pages
2--34 have identical extracted text in both editions. All 21 public PDF font
programs are embedded, all pages have extractable text, and compilation has no
undefined citations, unresolved references or overfull boxes. Each source
archive was extracted and compiled independently: its 11 members reproduce the
corresponding 34-page document's text and page dimensions. All 12 citation keys
are used, and all 110 TeX references resolve to the 102 unique labels.

The following hashes identify the sources after this editorial revision. They
supersede the earlier source table for current byte identification, without
changing the scope of the original mathematical review.

| File | SHA-256 |
| --- | --- |
| `paper/tex/main.tex` | `4fd67b9af8cc4a23af7a6dd3340b1ef94ba41e8636aeff15fe4397f7d6df997e` |
| `paper/tex/metadata.tex` | `ed01eb9df3ac70ad87fe9f8e115f1485329eaf01e4826da85f93512b94e26111` |
| `paper/tex/references.bib` | `2000d5c79a955ab36f6e0c8cb06e27f00fb8eaee25f55b67ec7bb21bb7a21676` |
| `paper/tex/sections/completion.tex` | `acae2c4e74fd02a82d09c641bcd6cc3a01fd53357bed570e12e01135e4147a86` |
| `paper/tex/sections/core.tex` | `ee45c01efe6f9ba613b589844ca819a42286b7b17812520d4965b71eabbe137e` |
| `paper/tex/sections/formalization.tex` | `3b69be4a219a8f88aed1abe262cee77fb8a58014914cdfe344937c1c0ad27c9a` |
| `paper/tex/sections/geometry.tex` | `83a2cea8b6401a1db5c77fc9093dbea7f7a8931a60719b18f2d98620633738e4` |
| `paper/tex/sections/introduction.tex` | `7f201c60e73429157297ccc713037d5d1bd7a0a87c7b2215a66aae64697e9a3e` |
| `paper/tex/sections/reduction.tex` | `e55fe4a381c62078958c263360e9d60c340b9ca2887e730f6dc185634d454c45` |
| `paper/tex/sections/stability.tex` | `b3d4b80056e5bd91e2229eaae7f3d64d41013b126793da1dfef8c4cbc0699093` |


## Parameter-cleanup review: 26 October 2026

This checkpoint supersedes the construction parameters in the earlier reviews,
without rewriting those historical records. The current choices are
`q=16(n+1)`, `H=2^4200(S+1)^14`, with the strict quarter-signal error window.
The point and coordinate-bit envelope degrees are 140 and 280.

An independent subagent, uninvolved in selecting or implementing these parameters
and given no author derivation history, compared the frozen old and final sources.
It found all 28 mathematical environments retained, with 27 statement bodies
unchanged and only the quantitative theorem's error-window statement altered.
It reviewed every changed hunk in eight Lean modules, the changed theorem headers,
the actual final theorem hypotheses, all geometric/catalogue/freezing conditions,
complete cost accounting, the integer threshold and effective encoding argument.
No open issue requiring correction was found.

It independently recomputed all 178 old snapshot hashes, all current/original
module manifest hashes, and all 131 raw full-verification log hashes. Parsing
actual compiler outputs reproduced 883 axiom queries over 882 declarations,
128 per-file checks and the three permitted standard axioms. The final theorem's
external hypotheses are unchanged. It also matched both PDF builds to their
current mathematical sources; it did not claim a separate visual page review.

The full local independent report has SHA256
`b31494634349bd36e910b03021311b5dfa3eb56456a62d7f4b3a00f0788cb6a1`.
The public PDF has SHA256
`949202f13e88a6e89dd79c01be894fdd8fce9886f02c767c49edc84b8413412a`.
The full verification summary has SHA256
`ca787637b46d23bc591ba31345670f5b1f0ea7c5837b2346d2f8c8fd887fbb7d`.

This is an independent LLM review of the change, not human peer review or a new
proof from scratch of every unchanged dependency. The explicit convex-optimum
premise and natural-language complexity/integer-scaling/threshold-bit arguments
retain the boundaries documented in the formalization guide. A separate helper
who previously considered H-scale candidates supplied only an auxiliary check;
that helper's involvement was disclosed and it was not used to claim independence
of this final review.


## Second-review local corrections: 26 October 2026

A fresh independent subagent, uninvolved in the edits and given no author
history, checked the second-review recommendations against the formal source.
It confirmed the equal-colour condition for source-class costs, palette forcing
only in the canonical-fan conditional problem, and the separate lower/upper
transfers for the deleted edge class. These correct overview and figure wording;
they do not repair a missing step in the formal proofs.

The revised five figures identify the source-to-bundle count, the same fan's
proper crossings with grid and core, the grid shading conventions, uniform
rank-support separation, and both directions of the cost comparison. The
reviewer recomputed the representative Figure 2 intersections with exact
rationals and visually checked the final five figure pages.

All 28 mathematical environments and all 27 proof environments are byte-identical
to the restored parameter-cleanup baseline. The main preamble and six formal
section files are unchanged. All 128 Lean sources and the other six verification
inputs match the existing 383.203-second run. The reviewer verified every one of
the 131 compressed log chunks and reparsed 883 axiom queries covering 882
declarations, with only the three standard axioms and five existing warnings.
**No new full Lean build was performed for these exposition-only edits.**

Both editions remain 34 pages. Their 16-member source archives were independently
unpacked and compiled offline; all extracted text and rendered pixels match the
respective final PDF. Pages 2--34 also have identical pixels across editions.
All 108 labels remain and all 138 references resolve. No review issue remains
within this local-change scope; this is an LLM audit, not human peer review.

Baseline public PDF SHA256:
`949202f13e88a6e89dd79c01be894fdd8fce9886f02c767c49edc84b8413412a`.
Final public PDF SHA256:
`6d7137d08e5ec1ff43521b278e002882d6cadf8f13d94d2f4a28f058a560479a`.
Full local independent report SHA256:
`db6e86f5049e71733fbfa36ec164061154f6c6d64e6e6c3fc73010db4a68ec93`.


## Abstract and Overview review: 26 October 2026

The abstract and the first two Overview subsections now explain source cuts,
selected edge classes and completion costs before introducing the auxiliary
geometry. Figure 1 replaces the four-stage representation/matrix sequence with
a source-vertex-to-bundles expansion and a separate crossing-relation schematic.
The caption distinguishes local bundle views from global positions and the
relation connector from a target edge. No new mathematical claim is intended.

A fresh independent subagent, uninvolved in author edits, checked the changed
semantics against the formal amplification, geometry, stability and decoupling
interfaces. It independently checked the two displayed four-edge bundles with
exact rational orientations and inspected final pages 1 and 3--6. No unresolved
issue remains in this local scope. All 28 mathematical environments and 27
proofs are byte-identical to the preceding checkpoint, as are the entire
parameter subsection, main.tex outside the abstract and all other TeX/bib files.

All 134 existing Lean verification inputs (128 source files) remain identical.
The reviewer reparsed the 131 historical log chunks and 883 axiom queries for
882 declarations; **no new full Lean build was performed**. The 383.203-second
run remains the applicable prior record, with unchanged formalization boundaries.

Separately, the integration workflow recompiled both 16-member source archives
offline and compared all text and page pixels. Both editions have 34 pages;
only page 1 differs between editions. All 108 labels and 138 references resolve.
This is a local LLM review, not human peer review or a new full-paper proof.

Reviewed public PDF SHA256: `ff59ffa8a1e0c6a2eae24fcfce31c95f135b3a7f75f3b15a6e979d3f30e9fa5e`.
Full local independent report SHA256: `a22cc180ea5b0414cb78bd650641bd1e8566c6ebd071e1d38c9f5f6511f43d86`.


## Literature and prose review: 26 October 2026

Status: **PASS within the scope of an independent LLM revision audit.** A fresh
subagent, without the author's conversation history and without authoring the
revision, checked the complete before/after TeX/Bib diff and the primary passages
behind the two proof substitutions and two additional attributions.

The abstract independent-blowup value follows exactly from Borgs et al., STOC
2006, p.268, after converting their normalized MaxCut by the squared vertex
count. The retained geometric paragraph identifies the required blowup. The
convex six-point optimum follows from Ábrego et al., Theorem 7; the two conditional
added-cost examples remain. The reviewer independently enumerated all 2^15 edge
colourings and verified the printed witnesses and conditional minima 2 and 3.
Hurtado et al., §3 p.341, is cited for standard double-chain geometry only.
Croce–Dacorogna, Theorem 1.1, supplies the one-dimensional norm bound by the
checked anti-periodic extension; it does not replace the quantitative stability
proof. None of these citations weakens the construction-specific obligations.

All 28 statements and 141 displayed formula blocks are byte-identical. All
27 proof environments remain: 16 unchanged and 11 with reviewed prose or
citation edits. The abstract, Overview, five figures, and parameter definitions
are unchanged. The reviewer found no lost qualifier, incorrect normalization,
new precolouring restriction, or gap caused by the shortened NP proof.

All 128 Lean source files and six other verification inputs remain byte-bound
to the actual 383.203-second verification. The reviewer reparsed 131 command
logs, 883 axiom queries and 882 distinct declarations; only the same three
standard axioms and five existing warnings remain. No new full Lean run is
claimed. The blowup and one-dimensional estimates remain proved in Lean, so the
new paper citations introduce no additional formal assumptions.

The final public PDF has 34 pages and 26 embedded font programs. The independent
reviewer inspected pages 2, 7, 15, 25, 33 and 34, and verified that the repository
footnote displays the full GitHub address and has the exact URI annotation.
The author separately rendered and overviewed all pages. Both public and local
submission source archives passed fresh offline compilations, matching each
edition's extracted text and every rendered page pixel. No undefined references,
missing glyphs, or box warnings remain.

This is a revision audit, not human peer review, a new proof of every unchanged
result, or certification that the literature search is exhaustive. The detailed
28-result search matrix, dated queries, primary-source PDFs, revision diff, and
independent report are retained in the local task evidence. The final version
record contains the source and artifact bindings.

Independent report SHA256:
`eed952d247cf850946db79c2e6c15ba7fc6aab9ee18203d603d849bc5d4b0db8`.
Public PDF SHA256:
`f5dc935b11945ac47f755345dfa43ca7e3381d60a3eb9f2a234b075613385ef9`.


## Threshold-decision wording review: 26 October 2026

A subsequent one-sentence correction makes the introduction explicitly state
NP-completeness for the threshold decision version and NP-hardness for exact
minimization. A fresh independent subagent verified the exact requested
replacement as the only change in the 15-file TeX/Bib source tree, checked its
consistency with the abstract, main theorem, definition and final proof, and
confirmed that all 28 statement environments, 27 proofs and 134 Lean inputs
are unchanged. Review result: PASS, with no findings within this narrow scope.
Both editions compile to 34 pages; only page 1 has changed text. The author
inspected both revised first pages. No full proof replay or new Lean run was
performed for this wording correction.

Independent report SHA256:
`3e15f4c254b3f184169a7118cbe1bf7bcc4553e72cdd53acfc6a8fb3dc46b3af`.
