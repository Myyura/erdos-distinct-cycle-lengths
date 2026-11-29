# The asymptotic constant for graphs with distinct cycle lengths

Zhe Zhang, Zekun Wang and Renwen Tian. These authors contributed equally to this work.

Theorems 1.1–1.4 appear in the introduction. Section 5 proves the numerical bounds on the asymptotic coefficient $C$, and Appendix A gives the full five-graph packing for the lower bound. [Read the paper (PDF)](paper.pdf) · [LaTeX source](source/main.tex)

## Verify the five-graph packing

From this directory, run the verifier with Python 3.10 or later. It uses the standard library.

```sh
python3 -I -B certificates/verify_certificate.py
```

The script reads the 18 scaling intervals printed in Appendix A, enumerates the cycles of the five graphs and checks the packing density on all 53 intervals between consecutive endpoints. It uses rational arithmetic for the comparison $4(R-M)=15680687/6400000>2.45>22/9$, where $R$ and $M$ are the integrated rank and edge length. A successful run prints

```text
18 rows, 53 intervals, maximum density 1
R = 969991/800000, M = 614361/1024000, 4(R-M) = 15680687/6400000
```

[Certificate revision cited in the paper](https://github.com/Myyura/erdos-distinct-cycle-lengths/tree/cdfc1a7014b9afa5c19ddd8692bdb77b4e574985/papers/asymptotic-constant/certificates) · [Verification script](certificates/verify_certificate.py) · [Certificate input](certificates/certificate.tex) · [Appendix in the manuscript source](source/certificate.tex)

## Build the paper

From this directory, with pdfLaTeX, Latin Modern and PGF/TikZ installed, run

```sh
cd source
pdflatex main.tex
pdflatex main.tex
```

The output is `source/main.pdf`. The references are included in the source.
