# Manuscript

**Two-colour crossing minimization in complete geometric graphs is NP-hard**, by **Myyura**, **The Kai Project**. The current revision is dated **26 October 2026**. Read the [PDF](manuscript.pdf) or edit the [LaTeX project](tex/main.tex).

The revision brings the main theorem forward, adds a construction overview and five explanatory figures, and retains the full mathematical proof structure. The rank-program lemma now states its dependence on all macro and dummy spacings explicitly. The ordinary-program offset uses $(j-1)T$ for the paper's one-based index, matching the zero-based Lean recipe. The parameter cleanup uses $q=16(n+1)$ and $H=2^{4200}(S+1)^{14}$, with the associated Lean bounds revised together. The point bound has degree 140 and the coordinate-bit budget has degree 280. Verification procedures and their scope are documented in the repository; the introduction contains the repository link and the AI-assistance statement.

The second-review corrections clarified the same-colour condition for the source signal and the conditional scope of palette forcing. All five figures make the relevant mappings and cost directions explicit. That checkpoint preserved the 34-page structure, all 28 mathematical statements and 27 proofs, construction parameters, and Lean sources.

The Abstract and Overview explain the source-cut encoding before the completion difficulty. Figure 1 separates a source vertex's expansion into complete bundles from the crossing relation between edge classes.

The literature and prose checkpoint replaces the abstract blowup-value proof with a citation to Borgs et al. (2006), and uses the established convex optimum for the six-point appendix example. It credits the standard double-chain construction and one-dimensional norm bound, while retaining the construction-specific and quantitative arguments. Repetitive explanations have been shortened, and the introduction gives the full repository URL in a footnote. That checkpoint preserved all 28 mathematical statements, 141 displayed formula blocks, the Overview, five figures, and all Lean inputs. Both editions have 34 pages. A subsequent one-sentence correction explicitly assigns NP-completeness to the threshold decision version and NP-hardness to exact minimization.

The current local clarification adds a four-contribution cancellation table for selected edges, spells out two intermediate stability estimates, and cites the linear-time construction of permutation representations. Both editions remain 34 pages, with five figures and two tables. All 28 mathematical statements, the construction parameters, the Overview, and all 235 inputs of the current Lean verification remain unchanged. An independent subagent checked the changed formulas and their existing Lean interfaces; no new full Lean run was needed. See the [current verification checkpoint](../verification/audit/README.md#local-clarity-revision-26-october-2026).

## Source layout

- `tex/main.tex` contains the preamble, abstract and document structure; `tex/metadata.tex` supplies the public author metadata.
- `tex/sections/introduction.tex` gives the main theorem, related work, preliminaries and NP membership.
- `tex/sections/overview.tex` explains the source encoding, edge classes and parameter roles before the technical proofs.
- `tex/sections/stability.tex` proves continuous stability, finite-grid localization and probe freezing.
- `tex/sections/geometry.tex` gives the crossing tables, common quantitative margins and deterministic rational realization.
- `tex/sections/core.tex` analyzes source amplification, palette forcing and the computable core baseline.
- `tex/sections/reduction.tex` accounts for the complete drawing and proves the single-instance threshold equivalence.
- `tex/sections/completion.tex` is the direct-completion obstruction, placed after the references as Appendix A.
- The five `tex/sections/figure-*.tex` files contain editable TikZ drawings; `tex/references.bib` contains the 16 bibliography entries.

There are 15 source files. Figures are compiled from TeX, so the source package needs no separate image assets. The source archive also includes the generated `main.bbl`. The document retains 11-point type and one-inch margins. The original formalization section, including its numerical encoding bounds, is preserved in [formalization-notes.md](formalization-notes.md).

## Build and verify

From a maintained Git checkout, run `python3 verification/tools/build_paper.py` at the paper directory. A supported LaTeX engine (`latexmk`, `pdflatex`, or `tectonic`) is required. Inspect the resulting PDF, then update the byte manifest with `python3 verification/tools/repository.py refresh` and build the public archives with `python3 verification/tools/repository.py export`. These commands do not upload or submit the paper.

An optional local submission edition is built with `python3 verification/tools/build_paper.py --edition arxiv`. It copies the public mathematical source and reads its separate author metadata from the ignored `.local/arxiv/metadata.json`. Its generated source, PDF and archive remain under `.local/arxiv/` and are excluded from public exports.

The paper and accompanying documentation are licensed under **CC BY 4.0**; code has the separate license described in the [repository license notice](../LICENSE). See the [formalization scope](../docs/formalization.md), [effective reduction](../docs/effective-reduction.md), and [verification overview](../verification/audit/README.md) for the precise mathematical and computational boundaries. The paper retains the conservative local budget `2 S W^4` and strict gap `4 (E_minus + E_plus) < Delta`.

The [submission notes](submission-notes.md) record requirements checked on 22 October 2026. No submission has been made as part of this revision.
