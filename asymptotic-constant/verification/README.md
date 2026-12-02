# Replaying the paper

From the paper’s `lean` directory, fetch the pinned mathlib cache once and run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

[verify.sh](verify.sh) first checks the 18-row packing certificate using exact rational arithmetic. It then invokes [check_lean.py](check_lean.py) in the pinned Lake environment. The verifier compiles every project module in dependency order into a fresh temporary directory, checks that the public import root includes all source modules, and reads the transitive axiom report produced by [Audit.lean](../lean/Audit.lean).

The Linux and macOS replay runs one Lean compiler at a time. Each process uses one thread and is stopped if sampled resident memory exceeds 2,200 MiB. Memory figures in the [saved replay log](results/lean-audit.txt) are for individual compiler processes, sampled every 50 ms. The [theorem index](../lean/README.md) maps the manuscript numbering to Lean declarations.

The recorded replay used Lean 4.34.1 on macOS arm64. It checked 554 Lean files and audited 207 declarations. The largest sampled resident set was 1,907 MiB.
