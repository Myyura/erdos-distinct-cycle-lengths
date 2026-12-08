# Lean verification

The public tree contains 228 dependency modules and `Q4.lean`, for
229 checked sources. The explicit verification entry
`Q4.Candidate.ComplexityFormalization` imports the original mathematical proof
and 101 added complexity modules. This is an audit aggregate, not a minimal
dependency closure of one theorem.

All 127 modules of the preceding mathematical proof are unchanged by this
extension. Eight of those already contained the 26 October parameter cleanup;
their distinct historical and current digests remain recorded. The 45 excluded
historical modules remain excluded. The four foundational modules `Counting`,
`CleanWire`, `SimultaneousFlip`, and `JointProbe` retain their historical bytes.

## Run

The toolchain is Lean 4.34.1. `lake-manifest.json` pins mathlib to
`d13f23b723b8a846827a245b89c10fc7d3f11612` and fixes its transitive dependencies.
With elan and Python 3 installed, initialize the pinned dependencies and their
official build cache from this directory:

```sh
lake exe cache get
python3 verify.py
```

`lake update` is unnecessary and may change the lock file. The verifier itself
does not install tools or request a dependency update. A fresh dependency setup
may need network access through Lake; a populated dependency cache works offline.

From the paper directory the same verification is `python3 lean/verify.py`.
The executable names default to `lake` and `lean` on `PATH`; set `LAKE`/`LEAN` or
pass `--lake`/`--lean` to select installed alternatives. Python uses only its
standard library. No user-specific path is required.

The default machine-readable result is `build/verification/summary.json`, with
one log per command in that directory, with paths here relative to `lean/`.
`--output-dir PATH` changes the run directory;
`--summary PATH` also saves the final JSON elsewhere. The committed
`verification-summary.json` records the latest maintained full run and is not overwritten
by the default command.

For a source-only check, run `python3 audit_sources.py`. The optional
`--original-root PATH` checks historical bytes against their separate `original_sha256` digests.
Current public bytes must independently match `sha256`; an intentional revision
does not weaken either comparison.

## What is checked

1. The actual source set equals the manifest, and the root explicitly imports
   every retained module exactly once.
2. Recomputing the verification entry's local import closure gives exactly the retained
   set. Source/configuration hashes match `source-manifest.json`.
3. A comment/string-aware scan rejects proof holes, custom axiom declarations,
   `native_decide`, and unsafe/implementation-replacement declarations.
4. The pinned Lean version is checked, `lake build Q4` succeeds, and every one of
   the 229 sources is re-elaborated separately with `lake env lean`.
5. Each retained `#print axioms` query is matched to its actual compiler output.
   All dependencies must be among `propext`, `Classical.choice`, and `Quot.sound`.
   Existing per-module queries and historical root-only queries are retained.
   The manifest's `required_declarations` must all appear in that output;
   `--require-theorem NAME` adds a mandatory query check without replacing any
   manifest requirement. This audits selected declarations, not every one.
6. All source, configuration, manifest, and verifier hashes are unchanged after
   the run; the source set and closure are checked again.

`source-manifest.json` records original module paths relative to the historical
project, separate original/current SHA256 digests, every direct import, and the
excluded-module list. New modules carry `added_in` provenance rather than fabricated historical paths.
The audit still reports the eight earlier intentionally revised modules. Those
historical paths are provenance data, not dependencies of this checkout.

## Scope and trust

The primary declaration is `Q4.Candidate.BitReduction.integer_reduction_polynomial`. The required audit set also includes the
unchanged original complete-graph reduction and the deterministic, threshold,
integerization and operational verifier interfaces. Exact statements and the
input domains are listed in [the formalization guide](../docs/formalization.md).

The construction and verifier use explicit Boolean-word/list algorithms and
their stated cost semantics. Intermediate raw rational words are bounded, not
just reduced output coordinates. The operational checker has finite program
syntax, deterministic rule-based execution and a bounded-certificate iff for
the original target language. Generic compilation to a selected standard
Turing/register machine and arbitrary flat-bitstream parsing are not included.

The known convex complete-graph optimum remains the explicit hypothesis
`∀ m, ConvexOptimum m (knownZ m)`. The source hardness and convex optimum are
supplied by the cited literature, not by custom Lean axioms. This repository
does not define a standard machine complexity class and then claim its NP
membership theorem; it proves the stated concrete verifier and reduction
interfaces.

Verification trusts the Lean kernel/runtime, installed toolchain and machine,
and pinned mathlib/dependency build artifacts. It does not independently rebuild
or audit all of mathlib. No unchecked native-decision proof is introduced by the
retained local sources. A successful run certifies these exact statements and
their hypotheses; correspondence with the paper requires semantic review.
