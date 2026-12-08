# Lean 4 companion and verification scripts

This directory accompanies the revised article *The asymptotic constant in Erdős’s problem on distinct cycle lengths*, by Zhe Zhang, Zekun Wang and Renwen Tian. The [theorem index](../lean/REVISED.md) uses the numbering of the manuscript with the prescribed-order big-O bound. It lists the hypotheses of the two numerical deductions in Section 7. [Lean sources](../lean/DistinctCycleLengths/) · [Axiom audit](../lean/Audit.lean)

## Reproducing the results

Reference [15] links to a fixed revision on the `lean/revised-paper` branch. To obtain the sources, clone that branch, then check out the revision printed in [15].

```sh
git clone --branch lean/revised-paper https://github.com/Myyura/erdos-distinct-cycle-lengths.git
cd erdos-distinct-cycle-lengths
```

From `asymptotic-constant/verification/`, with Python 3.10 or later, run

```sh
python3 -I -S -B verify_numerics.py
```

The script reads the printed nine-row table, then checks the lower and upper certificates in separate temporary directories. The graph data, exact parameters, source notes, and upstream replay are in [inputs/](inputs/). The entry point checks the archive digests and compares the readable Python sources below against the copies that run.

| Result | Reproduction and scope |
|---|---|
| §6, five graphs | [Verifier](verify_five_graphs.py) and [article table](inputs/five-graph-table.tex). All 24 length intervals satisfy capacity, and the rational profit is 70379887/28725000. |
| Proposition 7.1 | [Packing scripts](certificates/packing/). Reconstruct the metric edge laws, their cycle densities and the integration ledger. The 969 fixed laws and 3,150 further laws give the strict lower bound 1.575237708669818346654938. |
| Corollary 7.2 | [Two-state scripts](certificates/two-state/). Check 8,036 catalogue entries and the upper area bound 2.4856437801652563. The passage to every irreducible kernel uses the classification and induction described in [Cycle weights on irreducible kernels (PDF)](kernel-weights.pdf). The [source](kernel-weights.tex) and the original case analyses in the two-state archive identify the supporting mathematical arguments. |

To run the 57 upstream finite checks as well, use `python3 -I -S -B verify_numerics.py --kernel-replay`. They run serially. The [manuscript numerical replay](results/revised-numerics.txt) records the two bounds. The [upstream replay receipt](results/revised-kernel-replay.json) records each of the 57 exit codes and the upstream scope statement. The [Lean data generators](.) produce the finite witnesses consumed by the kernel. The Python results and the hypotheses of the corresponding Lean declarations are reported separately in the theorem index.

## Rebuilding the Lean proofs

Use the Lean toolchain and mathlib revision pinned in the [Lean project](../lean/). On macOS or Linux, starting in that directory, run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

The second command replays the numerical certificates, compiles the Lean modules in dependency order in a fresh temporary directory, and checks the dependencies printed by `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are admitted. Any mathematical hypothesis of a numerical implication also appears in its theorem type. The compiler runs in a single process with a single thread and an RSS guard.

The [revised Lean audit](results/revised-lean-audit.txt) lists all 359 audited declarations and identifies the exact proof-source revision.

The [original theorem index](../lean/README.md) and [earlier replay](results/lean-audit.txt) refer to arXiv v1.
