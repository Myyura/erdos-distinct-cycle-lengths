# Two-state price and kernel checks for Corollary 7.2

Run the commands on this page from the [verification directory](../../). The proof for kernels outside the catalogue appears in Appendix C of the supplementary material, starting with §1, equation (1). [Paper on arXiv](https://arxiv.org/abs/2611.39523)

The finite metric catalogue contains the 8,032 kernels at ranks three through eight and four exceptions. The verifier uses diagonal interpolation on 8,000 entries and explicit distributions on actual cycles for 36. An integer deficit budget exhausts all 805 products below the exponential threshold, including the empty product. The finite hull has 72 vertices. Appendix B bounds the convex price by its chords on a uniform mesh of width $2^{-16}$ up to 33 and integrates the remaining exponential tail. The directed rational computation gives **$\int q\le 2.4856437801253596 < (1.57659245849)^2$**. The Lean area proof uses adaptive chords and an exponential tail after 40. Combining the price with gluing and the irreducible-kernel theorem gives the upper bound on $C$. [Uniform-mesh replay](../../verify_trapezoid_upper.py) · [Lean area](../../../lean/DistinctCycleLengths/V2CertifiedArea.lean) · [Diagonal witnesses](diagonal.py) · [Generator parameters](../../inputs/two-state-parameters.json)

## Independent kernel census

The census requires a C++17 compiler and the nauty programs `geng` and `labelg`. With them on the search path, run

```sh
unzip -q inputs/kernel-census.zip
python3 -I -S -B kernel-census/verify-census.py inputs/two-state-certificate.zip
```

Alternatively, pass `--nauty-dir /path/to/nauty2_9_3`. For every admissible order the program generates simple biconnected graphs, tests deletion of every vertex pair and excludes nontrivial three-edge cuts. Canonical labelling compares the survivors with the graphs read from the actual certificate rows, including all 83 rank-nine packets. Both sets were duplicate-free and identical at every order. The totals by rank 3 through 9 were 1, 2, 8, 49, 484, 7,488 and 156,068, or **164,100 classes** in all. The archive includes the per-order receipt, two earlier ear-augmentation checks and their input graphs. [Census archive](../../inputs/kernel-census.zip) · [nauty](https://pallini.di.uniroma1.it/)

For the rank-nine score, entry 5 of the upstream archive reconstructs the cycle weights for each graph from the 83 compressed witness packets. It tests simplicity of each support, all edge loads, the cap and all 511 nontrivial character inequalities. Its lower score surplus on the 156,066 ordinary graphs at coefficient 849/1000 is at least 17084222678/10¹². At 1699/2000 the same weights give surplus greater than 0.00453 by the coefficient identity in Appendix C, Section 2. [Replay receipt](../../results/kernel-replay.json)

## Two-gap fans and the upstream checks

In the high-rank triangle case the remaining core pairs are two copies of K₃,₃ at ranks 17–29, or K₃,₃ and W₄ at ranks 17–21. The supplementary material proves the rank identity r = 6 + h + k + t for the two gap lengths h ≤ k and the number t of retained terminal spokes. It reduces the extension beyond the original finite list to a zero gap and a second gap of length 21, 22 or 23. The verifier reads five SHA-256-pinned inputs from the two-state archive and reconstructs the physical edge loads and rational cycle weights with the original finite algorithm. [Two-gap verifier](../../verify_two_gap_fans.py)

| Finite comparison | Oriented proposals | Prime charts | Minimum directed surplus, in units of 10⁻¹⁵ |
|---|---:|---:|---:|
| Original bounded range | 3,938 | 2,634 | 32,533,578,794,561 |
| Additional zero-gap cases | 29 | 16 | 40,280,945,781,917 |
| Complete two-piece family | 3,967 | 2,650 | 32,533,578,794,561 |

The additional prime charts comprise four with a direct edge and twelve with an identified terminal. To run just this extension, use `python3 -I -S -B verify_two_gap_fans.py --long-only`. The complete run appears in the [two-gap output](../../results/two-gap-fans.txt).

The two-state archive contains 57 finite checks. Run `python3 -I -S -B verify_numerics.py --kernel-replay` to execute them serially. In the extracted two-state directory, `python3 -I -S -B kernel-replay.pyz --manifest` prints each command and its precise scope. For the two-piece proof, use the bounded ranges above. The mathematical reductions from arbitrary kernels to these finite tests are in Appendix C. [Receipt and scope of the 57 checks](../../results/kernel-replay.json)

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

The supplementary catalogue reserves can be reproduced with `python3 -B check_catalogue_reserves.py`. The calculation checks character loads and rational entropy lower bounds for all 8,036 entries. [Catalogue reserve output](../../results/catalogue-reserves.txt)
