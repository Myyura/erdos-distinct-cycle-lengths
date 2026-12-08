module
public import DistinctCycleLengths.V2DiagonalKnotData
public import DistinctCycleLengths.V2AtomPalette

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot72 : Attains knots[72].w knots[72].h := by
  change Attains (1/64) (123755673/1250000000)
  apply fromPair (q := fun _ => ((1/64),(123755673/1250000000))) (entropy_test_sound (shift := 6) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot73 : Attains knots[73].w knots[73].h := by
  change Attains (3/160) (574829829/5000000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 22) (.atom 25) : MixCode).value lookup)) ((.blend 0 (.atom 22) (.atom 25) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot74 : Attains knots[74].w knots[74].h := by
  change Attains (1/48) (626373309/5000000000)
  apply fromPair (q := fun _ => ((1/48),(626373309/5000000000))) (entropy_test_sound (shift := 6) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot75 : Attains knots[75].w knots[75].h := by
  change Attains (1/40) (1452102871/10000000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 25) (.atom 27) : MixCode).value lookup)) ((.blend 0 (.atom 25) (.atom 27) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot76 : Attains knots[76].w knots[76].h := by
  change Attains (5/192) (1500667381/10000000000)
  apply fromPair (q := fun _ => ((5/192),(1500667381/10000000000))) (entropy_test_sound (shift := 6) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot77 : Attains knots[77].w knots[77].h := by
  change Attains (1/32) (21710119/125000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 27) (.atom 29) : MixCode).value lookup)) ((.blend 0 (.atom 27) (.atom 29) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot78 : Attains knots[78].w knots[78].h := by
  change Attains (3/80) (2007381817/10000000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 29) (.atom 32) : MixCode).value lookup)) ((.blend 0 (.atom 29) (.atom 32) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot79 : Attains knots[79].w knots[79].h := by
  change Attains (1/24) (2181118237/10000000000)
  apply fromPair (q := fun _ => ((1/24),(2181118237/10000000000))) (entropy_test_sound (shift := 5) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
