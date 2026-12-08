# Packing certificates for Proposition 7.1

Run the commands on this page from the [verification directory](../../). [Appendix A verifier](../../verify_rescaled_lower.py) · [Exact output](../../results/numerics.txt)

The certificate in Appendix A consists of 964 fixed and 3,150 moving rows. It represents each three-dimensional box as a mixture of six tetrahedra of equal mass. The check integrates the residual density and its first moment on 45,647 intervals, proves that the reservoir covers the short-cycle demand and scales both metric lengths and packing mass by $199949/200000$. The rescaled profit exceeds the appendix's exact $L$ and gives **$C>1.575237740911354$**. [Exact replay](../../verify_rescaled_lower.py)

The packing archive also contains the 969-fixed-row witness used by Lean. With its 3,150 moving rows it gives **$C>1.575237708669818346654938$**. The finite fixed graph comparisons for this witness are detailed below. [Fixed layer](fixed.py) · [Moving layer](moving.py)

To check the moving histogram source against the original graph data, run `python3 -B generators/generate_k14_physical_groups.py --words --physical --check`. Lean matches all 3,106 affine rows and 44 prescribed rows to the physical capacity register. [Moving capacity theorem](../../../lean/DistinctCycleLengths/V2K14MovingConfirmed.lean)

## Fixed graph marginals

For the Lean deduction from the 969-row fixed witness, the following checks compare the physical laws to the polynomial envelopes.

| Fixed graph laws | Comparison |
| --- | --- |
| 896 affine and dilation laws | Enumerate the binary cycle space on the original graphs, retain the connected two-regular supports and recover the endpoint multiplicities. The 19,007,503 cycles give 81,502 endpoint groups. The published jumps agree at every rational endpoint, including rows with directed rounding. [Independent verifier](../../check_fixed_cycle_histograms.py) · [Counts and digest](../fixed-affine-histograms.json) |
| 71 simplex, spherical, tilt, box and product laws | Walk the physical cycles. Use normalized B-splines for the simplices, cut boxes by a half-space for sums of uniform variables, and bracket the spherical radii with rationals. Compare the resulting densities to the published upper polynomials on every common interval by exact Bernstein bounds. This checks 79,930 cycles and 22,542 intervals. [Verifier](../../verify_fixed_majorants.py) · [Output](../../results/fixed-majorants.txt) |
| Two prescribed laws | On the specified $K_{3,3}$ and $K_4$, Lean verifies the complete sets of 15 and seven cycles, their common positive metric laws, and the uniform band of each cycle. [Physical distributions](../../../lean/DistinctCycleLengths/V2K14FixedPrescribed.lean) · [Native row comparison](../../../lean/DistinctCycleLengths/V2K14PrescribedConfirmed.lean) |

From the verification directory run

```sh
python3 -B check_fixed_cycle_histograms.py --all
python3 -I -S -B verify_fixed_majorants.py
```

The Lean declaration combining the numerical endpoints takes the fixed coarse and fine capacity inequalities and the off-catalogue kernel theorem as inputs. The finite fixed-row checks above support the 969-row lower-bound comparison. Appendix A proves its stated bound with the rescaled 964-row witness. Appendix C proves the universal upper-bound input using its finite witnesses. [Lean declaration](../../../lean/DistinctCycleLengths/CurrentPhysicalInterval.lean)

The full-precision residual witness can be regenerated with `python3 -B generators/generate_residual_packing.py` from the verification directory. Its 49,280 pieces use integer Bernstein controls on a rational mesh. Lean checks the order of the intervals and evaluates the credit, long-chain demand and available supply of the resulting measure. The theorem index records the remaining fixed-layer comparison with the physical cycle laws. [Residual witness](../../../lean/DistinctCycleLengths/CurrentResidualPacking.lean) · [Theorem index](../../../lean/README.md)

## An affine witness for the abstract's lower bound

Keeping the 896 affine and dilational fixed laws together with all 3,150 moving laws gives a second witness for $C>1.5752$. Each fixed cycle is uniform on its interval between the two endpoint lengths. Summing these densities leaves 29,053 constant residual intervals. The long-chain demand is below 0.003277 and the short reservoir supplies more than 0.009999. The resulting rational profit exceeds $1.575202464375549^2$. Appendix A uses 964 fixed laws for the stronger printed endpoint. Run `python3 -I -S -B verify_affine_lower.py` from the verification directory to reproduce the affine witness. [Exact fractions](../../results/affine-lower.txt) · [Verifier](../../verify_affine_lower.py)
