# The asymptotic constant in Erdős’s problem on distinct cycle lengths

Zhe Zhang, Zekun Wang and Renwen Tian. These authors contributed equally to this work.

## Revised manuscript

The companion gives the Lean statements for Theorems 1.1–1.3, the nine-row five-graph certificate of Section 5, and the rescaled packing and convex price integral of Section 7. The theorem index identifies the hypotheses in the formal deductions of the two numerical bounds. [Theorem index](lean/REVISED.md) · [Verification scripts and inputs](verification/)

## Paper and certificates for arXiv v1

The authors submitted version 1 of this preprint to arXiv on 29 November 2026 in Combinatorics (math.CO). [arXiv:2611.39523](https://arxiv.org/abs/2611.39523)

Theorems 1.1–1.4 appear in the introduction. Section 5 proves the numerical bounds on the asymptotic coefficient $C$, and Appendix A gives the full five-graph packing for the lower bound. [Read the paper (PDF)](paper/arxiv-v1.pdf) · [LaTeX source](paper/source/main.tex)

## Lean formalization of arXiv v1

All 23 numbered theorems, lemmas and corollaries in v1 have Lean proofs. The theorem index links each manuscript number to its public declaration. The replay checks the arithmetic certificate and compiles and audits all proof sources under a single-process memory guard. [Theorem index and build instructions](lean/) · [Verification script](verification/verify.sh)

## Verify the five-graph packing

From this directory, run the verifier with Python 3.10 or later. It uses the standard library.

```sh
python3 -I -B verification/v1/verify_certificate.py
```

The script reads the 18 scaling intervals printed in Appendix A, enumerates the cycles of the five graphs and checks the packing density on all 53 intervals between consecutive endpoints. It uses rational arithmetic for the comparison $4(R-M)=15680687/6400000>2.45>22/9$, where $R$ and $M$ are the integrated rank and edge length. A successful run prints

```text
18 rows, 53 intervals, maximum density 1
R = 969991/800000, M = 614361/1024000, 4(R-M) = 15680687/6400000
```

[Certificate files for arXiv v1 (permanent link)](https://github.com/Myyura/math/tree/9fc379f81651af0f1f41469dabac81a0f961383c/asymptotic-constant/certificates) · [Verification script](verification/v1/verify_certificate.py) · [Certificate input](verification/v1/certificate.tex) · [Appendix in the manuscript source](paper/source/certificate.tex)

## Build the paper

From this directory, with pdfLaTeX, Latin Modern and PGF/TikZ installed, run

```sh
cd paper/source
pdflatex main.tex
pdflatex main.tex
```

The output is `paper/source/main.pdf`. The references are included in the source.
