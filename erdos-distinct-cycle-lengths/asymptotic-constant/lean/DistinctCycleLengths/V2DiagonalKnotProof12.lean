module
public import DistinctCycleLengths.V2DiagonalKnotData
public import DistinctCycleLengths.V2AtomPalette

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot96 : Attains knots[96].w knots[96].h := by
  change Attains (1/4) (8333333333/10000000000)
  apply fromPair (q := pairOf ((.blend 0 (.blend (5000000000000000000000/11612011193471705875493) (.atom 88) (.atom 75)) (.atom 94) : MixCode).value lookup)) ((.blend 0 (.blend (5000000000000000000000/11612011193471705875493) (.atom 88) (.atom 75)) (.atom 94) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot97 : Attains knots[97].w knots[97].h := by
  change Attains (1/3) 1
  apply fromPair (q := pairOf ((.blend (2/3) (.atom 94) (.atom 136) : MixCode).value lookup)) ((.blend (2/3) (.atom 94) (.atom 136) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot98 : Attains knots[98].w knots[98].h := by
  change Attains (1/2) (13333333333/10000000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 94) (.atom 136) : MixCode).value lookup)) ((.blend 0 (.atom 94) (.atom 136) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
