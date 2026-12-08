# Two-colour crossing minimization in complete geometric graphs is NP-hard

**Myyura** · **The Kai Project** · [中文说明](README.zh-CN.md)

This repository contains a proof of NP-completeness for the decision version of two-colour crossing minimization in a fixed complete geometric graph, together with Lean proofs and reproducible finite diagnostics.

The input consists of distinct rational points with no three collinear, encoded in binary, and an integer threshold. Every edge of the straight-line complete graph may independently receive either colour. The objective counts unordered pairs of properly crossing edges of the same colour. The result also holds for integer coordinates; exact minimization is NP-hard.

**Project:** [Published source snapshot](https://github.com/Myyura/two-colour-crossing-complete-geometric-graphs/tree/2da1ac3274b51c0df282a9ff52e5833f480e66ef) · [CI runs](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml). The verification record below describes the published source snapshot; current CI results are available through the CI link.

## Read the proof

| Resource | Contents |
|---|---|
| [Manuscript](paper/manuscript.pdf) · [LaTeX source](paper/tex/main.tex) | Mathematical proof and references. |
| [Theorem and scope](docs/theorem.md) | Exact input, quantifiers, reduction, and external results. |
| [Proof guide](docs/proof-guide.md) | Argument structure and corresponding Lean modules. |
| [Effective reduction](docs/effective-reduction.md) | Deterministic construction, binary complexity, and computable threshold. |
| [Formalization](docs/formalization.md) · [Lean instructions](lean/README.md) | Final declaration, verification procedure, and trust boundary. |
| [Verification summary](verification/audit/README.md) · [Provenance](docs/provenance.md) | What was checked and how the manuscript and formal proof relate. |
| [Finite diagnostics](verification/README.md) | Exact finite checks and their limited scope. |

The reduction outputs one complete graph instance. Its proof includes all completion edges and cross-class costs. The conservative estimates used in the formal assembly are a local bound of `2SW^4` and the strict gap `4(E_- + E_+) < Δ`.

## What Lean verifies

The original theorem `Q4.Candidate.ConstructedReduction.constructed_maxcut_instance`
proves the complete, freely coloured target drawing and both directions of the
threshold reduction. The complexity extension's primary declaration is

```text
Q4.Candidate.BitReduction.integer_reduction_polynomial
```

It connects the construction to explicit binary arithmetic and list algorithms.
The additional checked interfaces cover stage-specific raw intermediate widths,
whole-program running time and output bit bounds,
the computed integer threshold, denominator clearing, and a finite operational
verifier with polynomial certificate and execution bounds. The original 127
mathematical modules and the manuscript are unchanged by this extension.

The explicit external certificate remains `∀ m, ConvexOptimum m (knownZ m)`.
The known two-page complete-graph optimum supplies it; represented
permutation-graph MaxCut supplies source hardness. Both are precisely cited in
[theorem.md](docs/theorem.md#the-two-external-results).

The recorded local run built and individually rechecked **229 Lean source
files** with **Lean 4.34.1** and pinned dependencies. It matched **1740 axiom
queries covering 1726 distinct declarations**; their dependencies are
limited to `propext`, `Classical.choice`, and `Quot.sound`. These counts concern
the checked source set and selected queries, not a separate semantic audit of
every declaration. See the [machine-readable record](lean/verification-summary.json).

Resource bounds use the specified Boolean-word/list cost model. The reduction
accepts a validated nonempty permutation table and an arbitrary signed threshold;
the target verifier handles arbitrary word inputs. Generic compilation to a
selected standard Turing/register machine and parsing arbitrary flat binary
strings are outside the formalized interfaces. This is not a theorem stated in
a standard machine's NP class. The [formalization guide](docs/formalization.md)
gives the exact declarations and boundary. A separate implementation-independent
[review of this extension](verification/audit/new-manuscript-review.md#complexity-extension-review-26-october-2026)
passed within that scope. Verification trusts the Lean kernel,
runtime and pinned dependency artifacts; it does not rebuild all of mathlib.

## Repository layout

The manuscript and its sources are in `paper/`, the Lean project in `lean/`, and finite checks, audit records and release tools in `verification/`. The mathematical guides are in `docs/`.

## Reproduce and package

From the root of the math repository, enter the paper directory with `cd two-colour-crossing-complete-geometric-graphs`. Run the following commands with Python 3.10 or later.

```bash
python3 verification/tools/repository.py check
python3 verification/run_checks.py
python3 lean/verify.py
```

The first command checks the public package and manifests. The finite diagnostics use only Python's standard library. Lean verification additionally needs elan and the pinned toolchain/dependencies; follow the [Lean setup instructions](lean/README.md). Its default output is available through `lean/build/verification/`; the preserved results are in `lean/verification-summary.json`.

Maintainers rebuilding the paper should use a Git checkout. First run:

```bash
python3 verification/tools/build_paper.py
```

This needs a supported LaTeX engine (`latexmk`, `pdflatex`, or `tectonic`). Inspect the regenerated [PDF](paper/manuscript.pdf) before intentionally updating the release record:

```bash
python3 verification/tools/repository.py refresh
python3 verification/tools/repository.py export
```

Rebuilding can change PDF metadata and therefore its hash. `refresh` deliberately records the reviewed public files and requires a Git checkout; it is not part of checking the original release. The export command verifies the recorded files and their compilation binding, then writes `github.zip` and `public-source.tar.gz` under `.local/build/releases/`. It does not upload or submit them.

An optional local submission edition can use separate metadata from the ignored `.local/arxiv/metadata.json`. Running `python3 verification/tools/build_paper.py --edition arxiv` keeps that edition's source, PDF and submission archive under the ignored `.local/arxiv/` directory; those files are excluded from public exports.

The [CI workflow](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml) runs package and finite checks in one job and Lean verification in another. The latter prepares the environment with the [official Lean Action](https://github.com/leanprover/lean-action) and runs the repository's full verifier. It uses the official mathlib cache and disables reuse of GitHub project caches. Live results are listed in [GitHub Actions](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml); the successful verification recorded above is the latest local run.

## Attribution and licenses

Author: **Myyura**; affiliation: **The Kai Project**. Citation metadata is in [CITATION.cff](CITATION.cff). Code, including the Lean development and verification scripts, is licensed under **Apache-2.0**. The paper and accompanying paper documentation are licensed under **CC BY 4.0**. See the [license notice](LICENSE) for the boundaries and full license texts.

The work was prepared with AI assistance and includes separate LLM review sessions. Those reviews are not external human peer review. Finite diagnostic success is not a replacement for the universal proof or the stated formalization boundary.
