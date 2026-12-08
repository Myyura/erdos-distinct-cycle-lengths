module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot40 : Attains knots[40].w knots[40].h := by
  change Attains (1/49152) (1403623/5000000000)
  apply fromPair (q := fun _ => ((1/49152),(1403623/5000000000))) (entropy_test_sound (shift := 16) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot41 : Attains knots[41].w knots[41].h := by
  change Attains (5/196608) (1722661/5000000000)
  apply fromPair (q := fun _ => ((5/196608),(1722661/5000000000))) (entropy_test_sound (shift := 16) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot42 : Attains knots[42].w knots[42].h := by
  change Attains (1/32768) (814379/2000000000)
  apply fromPair (q := fun _ => ((1/32768),(814379/2000000000))) (entropy_test_sound (shift := 15) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot43 : Attains knots[43].w knots[43].h := by
  change Attains (1/24576) (5297721/10000000000)
  apply fromPair (q := fun _ => ((1/24576),(5297721/10000000000))) (entropy_test_sound (shift := 15) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot44 : Attains knots[44].w knots[44].h := by
  change Attains (5/98304) (162367/250000000)
  apply fromPair (q := fun _ => ((5/98304),(162367/250000000))) (entropy_test_sound (shift := 15) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot45 : Attains knots[45].w knots[45].h := by
  change Attains (1/16384) (7668633/10000000000)
  apply fromPair (q := fun _ => ((1/16384),(7668633/10000000000))) (entropy_test_sound (shift := 14) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot46 : Attains knots[46].w knots[46].h := by
  change Attains (1/12288) (9961899/10000000000)
  apply fromPair (q := fun _ => ((1/12288),(9961899/10000000000))) (entropy_test_sound (shift := 14) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot47 : Attains knots[47].w knots[47].h := by
  change Attains (5/49152) (1219743/1000000000)
  apply fromPair (q := fun _ => ((5/49152),(1219743/1000000000))) (entropy_test_sound (shift := 14) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
