# Numerical verification

From this directory, run the following commands with Python 3.10 or later. The first replays the five-graph packing in Section 5 and both bounds on $C$ in Section 7. The second checks the two-gap calculation in Appendix C. Use the Git commit cited in reference [15] to reproduce the published computations.

```sh
python3 -I -S -B verify_numerics.py
python3 -I -S -B verify_two_gap_fans.py
```

| Paper result | Inputs and method | Expected output |
| --- | --- | --- |
| Section 5, five-graph example | [Nine-row table](inputs/five-graph-table.json) · [Exact verifier](verify_five_graphs.py) | Maximum density 1 on the collection of 24 intervals and profit $70379887/28725000>22/9$. |
| Proposition 7.1, Appendix A | [Packing inputs](inputs/packing-certificate.zip) · [Rescaled packing](verify_rescaled_lower.py) | 964 fixed and 3,150 moving rows give $C>1.575237740911354$. |
| Corollary 7.2, Appendix B | [Two-state inputs](inputs/two-state-certificate.zip) · [Rational trapezoid sum](verify_trapezoid_upper.py) | 805 products and 72 hull vertices give price integral at most $2.4856437801253596<(1.57659245849)^2$. |
| Appendix C, finite kernel checks | [Catalogue census](certificates/two-state/README.md#independent-kernel-census) · [Two-gap verifier](verify_two_gap_fans.py) | All 8,036 catalogue graphs have witnesses. The two-gap check covers 3,967 oriented proposals and 2,650 prime charts. |

[Recorded numerical output](results/numerics.txt) · [Two-gap output](results/two-gap-fans.txt) · [Finite catalogue reserves](results/catalogue-reserves.txt)

To compare the Section 5 data row by row with the table in the arXiv source, run `python3 -I -S -B verify_five_graphs.py /path/to/article.tex`. The two main certificate archives have SHA-256 digests pinned in the verifier. It also compares their Python sources with the readable copies under `certificates/`.

## Proofs and certificates

- **Lower bound.** Appendix A uses a rescaled packing. The Lean proof of Proposition 7.1 uses a separate witness with 969 fixed rows and assumes bounds on its fixed-layer cycle density. Both witnesses use the same 3,150 moving rows. [Packing methods and fixed-layer checks](certificates/packing/) · [Lean statement](../lean/README.md#numerical-interval)
- **Upper bound.** Appendix B bounds the price integral and Appendix C proves the kernel theorem used outside the finite catalogue. The Lean deduction checks the finite catalogue and takes the off-catalogue theorem as a hypothesis. [Price and kernel checks](certificates/two-state/) · [Lean statement](../lean/README.md#numerical-interval)
- **Lean replay.** The Lean guide gives the commands for Theorems 1.1–1.3 and for the complete axiom audit. The journal replay `./verify.sh --journal` runs the finite checks and then compiles Lean. The independent isomorphism census uses nauty and has its own command. [Lean build instructions](../lean/README.md#reproduce-the-verification) · [Source-build record](results/core-build.txt) · [Axiom audit](results/lean-audit.txt)
- **Regenerating witnesses.** The generation scripts turn the certificate data into the witness modules checked by Lean. Commands for individual families are in the packing and price guides. [Generators](generators/)
