# Verification scripts and certificates for arXiv v2

This directory accompanies the arXiv v2 manuscript *The asymptotic constant in Erdős’s problem on distinct cycle lengths*, by Zhe Zhang, Zekun Wang and Renwen Tian. The [theorem index](../lean/REVISED.md) uses the numbering of the manuscript with the prescribed-order big-O bound. Theorems 1.1–1.3 have Lean proofs. For the Section 7 interval, the Lean lower bound uses a fixed-layer density comparison and the upper bound uses the cycle-weight theorem for off-catalogue kernels. The table below links the finite checks for the printed bounds. [Lean sources](../lean/DistinctCycleLengths/) · [Axiom audit](../lean/Audit.lean)

The structural proof for Corollary 7.2 is in Appendix C of the v2 supplementary material. Its kernel estimate is stated in §1, equation (1). [Paper on arXiv](https://arxiv.org/abs/2611.39523)

The first arXiv version has a separate [18-row five-graph packing certificate](v1/).

## Reproducing the finite computations

Use the repository revision printed in reference [15]. Run the commands below from `erdos-distinct-cycle-lengths/asymptotic-constant/verification/` with Python 3.10 or later. The graph tables, rational parameters and witness distributions are included. [All inputs](inputs/)

```sh
python3 -I -S -B verify_numerics.py
python3 -I -S -B verify_two_gap_fans.py
```

The first command checks the five-graph table and both numerical bounds in Section 7. It runs the rescaled packing and uniform trapezoid computations in Appendices A and B, then replays the alternative certificates used by Lean. Both input ZIP files are SHA-256 pinned. The legacy certificate sources in the archives are checked against their readable copies. The second command replays the revised two-gap calculation of Appendix C. [Section 5 and Section 7 output](results/revised-numerics.txt) · [Two-gap output](results/revised-two-gap-fans.txt)

| Article location | Download and source | What is checked |
|---|---|---|
| §5, five graphs | [Five-graph table data](inputs/five-graph-table.json) · [Verifier](verify_five_graphs.py) | Edge subsets forming cycles, the nine scaling intervals, their superposed densities and exact profit. |
| Proposition 7.1 and Appendix A | [Rescaled witness](verify_rescaled_lower.py) · [Packing inputs](inputs/packing-certificate.zip) | Physical graph laws, the upper cycle density and the rational bounds for capacity, demand, supply and profit. |
| Corollary 7.2 and Appendix B | [Trapezoid sum](verify_trapezoid_upper.py) · [Two-state inputs](inputs/two-state-certificate.zip) | Unit expected edge loads, mean intercepts, products of the two-state labels and an upper bound on the price integral. |
| Appendix C, finite kernel catalogue | [Independent census archive](inputs/kernel-census.zip) | Equality of the generated and certified sets of graph isomorphism classes, at each rank and order. |
| Appendix C, two rigid pieces | [Two-gap verifier](verify_two_gap_fans.py) · [Two-state input](inputs/two-state-certificate.zip) | Feasible weights on actual cycles of each prime fan in the required rank and gap ranges. |

The first two certificate archives can also be run independently. Extract the chosen ZIP, change to its `packing-certificate/` or `two-state-certificate/` directory, and run `python3 -I -S -B verify.py`. Each contains its own data and entry point.

### An affine witness for the abstract's lower bound

Keeping the 896 affine and dilational fixed laws together with all 3,150 moving laws gives a second witness for $C>1.5752$. Each fixed cycle is uniform on its interval between the two endpoint lengths. Summing these densities leaves 29,053 constant residual intervals. The long-chain demand is below 0.003277 and the short reservoir supplies more than 0.009999. The resulting rational profit exceeds $1.575202464375549^2$. Appendix A uses 964 fixed laws for the stronger printed endpoint. Run `python3 -I -S -B verify_affine_lower.py` here to reproduce the affine witness. [Exact fractions](results/revised-affine-lower.txt) · [Verifier](verify_affine_lower.py)

### Five graphs and the packing lower bound

The default input contains the exact rational table in JSON. To compare it row by row with the v2 arXiv source, pass the extracted source file to `verify_five_graphs.py`, for example `python3 -I -S -B verify_five_graphs.py /path/to/article.tex`. The verifier sums the jumps at all 25 distinct endpoints. The 24 bounded intervals have maximum density one. The first two attain one and the remaining intervals have density at most 1144/1149. The density vanishes above 81/25. The rank and cost give the exact profit 70379887/28725000. [Five-graph verifier](verify_five_graphs.py)

Appendix A retains 964 fixed and 3,150 moving rows. It omits the five-dimensional simplex, tilted-sphere and product-of-spheres distributions and writes each three-dimensional box as six equal tetrahedra. The check integrates the residual density and its first moment on 45,647 intervals, proves that the reservoir covers the short-cycle demand and scales both metric lengths and packing mass by $199949/200000$. The rescaled profit exceeds the appendix's exact $L$ and gives **$C>1.575237740911354$**. [Exact replay](verify_rescaled_lower.py)

The original archive also reproduces the 969-fixed-row witness used by Lean. With its 3,150 moving rows it gives **$C>1.575237708669818346654938$**. The finite fixed graph comparisons for this witness are detailed below. [Fixed layer](certificates/packing/fixed.py) · [Moving layer](certificates/packing/moving.py)

To check the moving histogram source against the original graph data, run `python3 -B generate_k14_physical_groups.py --words --physical --check`. Lean matches all 3,106 affine rows and 44 prescribed rows to the physical capacity register. [Moving capacity theorem](../lean/DistinctCycleLengths/V2K14MovingConfirmed.lean)

### Fixed graph marginals

For the Lean deduction from the original 969-row fixed witness, the following checks compare the physical laws to the polynomial envelopes.

| Fixed graph laws | Comparison |
| --- | --- |
| 896 affine and dilation laws | Enumerate the binary cycle space on the original graphs, retain the connected two-regular supports and recover the endpoint multiplicities. The 19,007,503 cycles give 81,502 endpoint groups. The published jumps agree at every rational endpoint, including rows with directed rounding. [Independent verifier](check_fixed_cycle_histograms.py) · [Counts and digest](certificates/fixed-affine-histograms.json) |
| 71 simplex, spherical, tilt, box and product laws | Walk the physical cycles. Use normalized B-splines for the simplices, cut boxes by a half-space for sums of uniform variables, and bracket the spherical radii with rationals. Compare the resulting densities to the published upper polynomials on every common interval by exact Bernstein bounds. This checks 79,930 cycles and 22,542 intervals. [Verifier](verify_fixed_majorants.py) · [Output](results/revised-fixed-majorants.txt) |
| Two prescribed laws | On the specified $K_{3,3}$ and $K_4$, Lean verifies the complete sets of 15 and seven cycles, their common positive metric laws, and the uniform band of each cycle. [Physical distributions](../lean/DistinctCycleLengths/V2K14FixedPrescribed.lean) · [Native row comparison](../lean/DistinctCycleLengths/V2K14PrescribedConfirmed.lean) |

From this directory run

```sh
python3 -B check_fixed_cycle_histograms.py --all
python3 -I -S -B verify_fixed_majorants.py
```

The Lean declaration combining the numerical endpoints takes the fixed coarse and fine capacity inequalities and the off-catalogue kernel theorem as inputs. The finite fixed-row checks above support the 969-row lower-bound comparison. Appendix A proves its stated bound with the rescaled 964-row witness. Appendix C proves the universal upper-bound input using its finite witnesses. [Lean declaration](../lean/DistinctCycleLengths/CurrentPhysicalInterval.lean)

### Two-state upper bound

The finite metric catalogue contains the 8,032 kernels at ranks three through eight and four exceptions. The verifier uses diagonal interpolation on 8,000 entries and explicit distributions on actual cycles for 36. An integer deficit budget exhausts all 805 products below the exponential threshold, including the empty product. The finite hull has 72 vertices. Appendix B bounds the convex price by its chords on a uniform mesh of width $2^{-16}$ up to 33 and integrates the remaining exponential tail. The directed rational computation gives **$\int q\le 2.4856437801253596 < (1.57659245849)^2$**. The Lean area proof uses adaptive chords and an exponential tail after 40. Combining the price with gluing and the irreducible-kernel theorem gives the upper bound on $C$. [Uniform-mesh replay](verify_trapezoid_upper.py) · [Lean area](../lean/DistinctCycleLengths/V2CertifiedArea.lean) · [Diagonal witnesses](certificates/two-state/diagonal.py) · [Generator parameters](inputs/two-state-parameters.json)

### Independent kernel census

The census requires a C++17 compiler and the nauty programs `geng` and `labelg`. With them on the search path, run

```sh
unzip -q inputs/kernel-census.zip
python3 -I -S -B kernel-census/verify-census.py inputs/two-state-certificate.zip
```

Alternatively, pass `--nauty-dir /path/to/nauty2_9_3`. For every admissible order the program generates simple biconnected graphs, tests deletion of every vertex pair and excludes nontrivial three-edge cuts. Canonical labelling compares the survivors with the graphs read from the actual certificate rows, including all 83 rank-nine packets. Both sets were duplicate-free and identical at every order. The totals by rank 3 through 9 were 1, 2, 8, 49, 484, 7,488 and 156,068, or **164,100 classes** in all. The archive includes the per-order receipt, two earlier ear-augmentation checks and their input graphs. [Census archive](inputs/kernel-census.zip) · [nauty](https://pallini.di.uniroma1.it/)

For the rank-nine score, entry 5 of the upstream archive reconstructs the cycle weights for each graph from the 83 compressed witness packets. It tests simplicity of each support, all edge loads, the cap and all 511 nontrivial character inequalities. Its lower score surplus on the 156,066 ordinary graphs at coefficient 849/1000 is at least 17084222678/10¹². At 1699/2000 the same weights give surplus greater than 0.00453 by the coefficient identity in Appendix C, Section 2. [Replay receipt](results/revised-kernel-replay.json)

### Two-gap fans and the upstream checks

In the high-rank triangle case the remaining core pairs are two copies of K₃,₃ at ranks 17–29, or K₃,₃ and W₄ at ranks 17–21. The supplementary material proves the rank identity r = 6 + h + k + t for the two gap lengths h ≤ k and the number t of retained terminal spokes. It reduces the extension beyond the original finite list to a zero gap and a second gap of length 21, 22 or 23. The verifier reads five SHA-256-pinned inputs from the two-state archive and reconstructs the physical edge loads and rational cycle weights with the original finite algorithm. [Two-gap verifier](verify_two_gap_fans.py)

| Finite comparison | Oriented proposals | Prime charts | Minimum directed surplus, in units of 10⁻¹⁵ |
|---|---:|---:|---:|
| Original bounded range | 3,938 | 2,634 | 32,533,578,794,561 |
| Additional zero-gap cases | 29 | 16 | 40,280,945,781,917 |
| Complete two-piece family | 3,967 | 2,650 | 32,533,578,794,561 |

The additional prime charts comprise four with a direct edge and twelve with an identified terminal. To run just this extension, use `python3 -I -S -B verify_two_gap_fans.py --long-only`. The complete run appears in the [two-gap output](results/revised-two-gap-fans.txt).

The underlying two-state archive also contains the original 57 independent and author-supplied commands. Run `python3 -I -S -B verify_numerics.py --kernel-replay` to execute them serially. In the extracted two-state directory, `python3 -I -S -B kernel-replay.pyz --manifest` prints each command and its precise scope. The older long-gap comparisons remain available there. The current two-piece proof uses the bounded ranges above. The mathematical reductions from arbitrary kernels to these finite tests are in Appendix C. [Original 57-command receipt and scope of each test](results/revised-kernel-replay.json)

| Upstream entries | Subject |
|---|---|
| 1, 22 | Upstream single-state envelope and area. Appendix B uses the separate two-state calculation. |
| 2–9, 23 | Low-rank labels, rank-nine transfers, exception graphs and wheel restorations. |
| 10–16, 24–29 | Square deletion and contraction, actual restorations and the remaining profiles. |
| 17–19, 30–31 | Cubic pentagons, marked caps, and the mixed-degree inequalities. |
| 20–21, 32–45 | Earlier long-gap estimates, triangle means, apex ties, wheels and fan reductions. |
| 46–57 | Weak pieces, finite restored parents, exceptional degree triples, bounded fans and degree elimination. |

Several local comparisons in Appendix C can be located directly in the JSON receipt by entry number.

| Appendix C comparison | Entries | Recorded finite calculation |
|---|---:|---|
| Adjacent and opposite sides of a square | 10–11 | The two partitions have 23 and 79 leaves. The certified minimum margins are respectively 68,537,819 and 9,640,850 in units of 10⁻¹². |
| Restoring square parents | 12–14, 24–29 | The verifier revalues 4,179 earlier vectors and checks 773 additional deletion parents and 35 contraction parents. At ranks 9–12 the residual deletion lists contain 12, 20, 15 and 7 profiles. Entry 29 reconstructs the 29 oriented deletion types from the singleton rank-nine case. |
| Cubic pentagon | 17, 30 | The three leaves give a lower bound of 361,893,839 × 10⁻¹² on the local contradiction margin. |
| Mixed degrees | 19 | The strong and weak comparisons examine 216 and 193 cyclic degree words, respectively, with 16,614 and 4,625 search nodes. The analytic tail bounds start at lengths 33 and 16. |
| Triangle mean increment | 32–34 | The three directed partitions have 1,714, 287 and 1,742 terminal boxes, respectively. They establish increments greater than 2.1964, 2.2132 and 2.2212 for the unrestricted, one-cubic-corner and two-cubic-corner hypotheses. |

The full-precision residual witness can be regenerated with `python3 -B generate_residual_packing.py` from this directory. Its 49,280 pieces use integer Bernstein controls on a rational mesh. Lean checks the order of the intervals and evaluates the credit, long-chain demand and available supply of the resulting measure. The theorem index records the remaining fixed-layer comparison with the physical cycle laws. [Residual witness](../lean/DistinctCycleLengths/CurrentResidualPacking.lean) · [Theorem index](../lean/REVISED.md)

## Rebuilding the Lean proofs

The supplementary catalogue reserves can be reproduced with `python3 -B check_catalogue_reserves.py`. The calculation checks character loads and rational entropy lower bounds for all 8,036 entries. [Catalogue reserve output](results/revised-catalogue-reserves.txt)

The 567 Lean modules supporting the non-numerical results were rebuilt in an empty project output directory with the pinned dependencies. [Source-build record](results/revised-core-build.txt)

To rebuild only Theorems 1.1–1.3 and print their transitive axioms, run the following from the Lean project. The checker compiles their project dependencies serially in a fresh directory.

```sh
lake exe cache get $(python3 ../verification/check_lean.py --main-theorems --imports)
lake env python3 ../verification/check_lean.py --main-theorems
```

Use the Lean toolchain and mathlib revision pinned in the [Lean project](../lean/). On macOS or Linux, starting in that directory, run

```sh
lake exe cache get $(python3 ../verification/check_lean.py --imports)
../verification/verify.sh
```

The second command replays the numerical certificates, compiles the Lean modules in dependency order in a fresh temporary directory, and checks the dependencies printed by `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are admitted. Any mathematical hypothesis of a numerical implication also appears in its theorem type. The compiler runs in a single process with a single thread and an RSS guard.

For the journal verification, `../verification/verify.sh --journal` also runs the original 57 finite checks, the independent fixed-row comparisons, the two-gap families and the character and reserve checks before compiling Lean. The independent isomorphism census uses nauty and has a separate command under “Independent kernel census.”

The [revised Lean audit](results/revised-lean-audit.txt) lists all 481 audited declarations and gives the SHA-256 digest of the public proof sources.

The [v1 theorem index](../lean/V1.md) and [earlier replay](results/lean-audit.txt) refer to arXiv v1.
