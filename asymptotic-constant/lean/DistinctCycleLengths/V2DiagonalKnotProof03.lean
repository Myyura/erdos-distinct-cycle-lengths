module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot24 : Attains knots[24].w knots[24].h := by
  change Attains (1/2097152) (17179/2000000000)
  apply fromPair (q := fun _ => ((1/2097152),(17179/2000000000))) (entropy_test_sound (shift := 21) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot25 : Attains knots[25].w knots[25].h := by
  change Attains (1/1572864) (112473/10000000000)
  apply fromPair (q := fun _ => ((1/1572864),(112473/10000000000))) (entropy_test_sound (shift := 21) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot26 : Attains knots[26].w knots[26].h := by
  change Attains (5/6291456) (693/50000000)
  apply fromPair (q := fun _ => ((5/6291456),(693/50000000))) (entropy_test_sound (shift := 21) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot27 : Attains knots[27].w knots[27].h := by
  change Attains (1/1048576) (164367/10000000000)
  apply fromPair (q := fun _ => ((1/1048576),(164367/10000000000))) (entropy_test_sound (shift := 20) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot28 : Attains knots[28].w knots[28].h := by
  change Attains (1/786432) (26881/1250000000)
  apply fromPair (q := fun _ => ((1/786432),(26881/1250000000))) (entropy_test_sound (shift := 20) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot29 : Attains knots[29].w knots[29].h := by
  change Attains (5/3145728) (264827/10000000000)
  apply fromPair (q := fun _ => ((5/3145728),(264827/10000000000))) (entropy_test_sound (shift := 20) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot30 : Attains knots[30].w knots[30].h := by
  change Attains (1/524288) (313887/10000000000)
  apply fromPair (q := fun _ => ((1/524288),(313887/10000000000))) (entropy_test_sound (shift := 19) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot31 : Attains knots[31].w knots[31].h := by
  change Attains (1/393216) (410299/10000000000)
  apply fromPair (q := fun _ => ((1/393216),(410299/10000000000))) (entropy_test_sound (shift := 19) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
