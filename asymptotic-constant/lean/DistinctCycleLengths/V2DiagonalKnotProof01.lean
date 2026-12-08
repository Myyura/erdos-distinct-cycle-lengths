module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot8 : Attains knots[8].w knots[8].h := by
  change Attains (5/402653184) (343/1250000000)
  apply fromPair (q := fun _ => ((5/402653184),(343/1250000000))) (entropy_test_sound (shift := 27) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot9 : Attains knots[9].w knots[9].h := by
  change Attains (1/67108864) (3263/10000000000)
  apply fromPair (q := fun _ => ((1/67108864),(3263/10000000000))) (entropy_test_sound (shift := 26) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot10 : Attains knots[10].w knots[10].h := by
  change Attains (1/50331648) (4287/10000000000)
  apply fromPair (q := fun _ => ((1/50331648),(4287/10000000000))) (entropy_test_sound (shift := 26) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot11 : Attains knots[11].w knots[11].h := by
  change Attains (5/201326592) (331/625000000)
  apply fromPair (q := fun _ => ((5/201326592),(331/625000000))) (entropy_test_sound (shift := 26) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot12 : Attains knots[12].w knots[12].h := by
  change Attains (1/33554432) (1259/2000000000)
  apply fromPair (q := fun _ => ((1/33554432),(1259/2000000000))) (entropy_test_sound (shift := 25) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot13 : Attains knots[13].w knots[13].h := by
  change Attains (1/25165824) (4133/5000000000)
  apply fromPair (q := fun _ => ((1/25165824),(4133/5000000000))) (entropy_test_sound (shift := 25) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot14 : Attains knots[14].w knots[14].h := by
  change Attains (5/100663296) (319/312500000)
  apply fromPair (q := fun _ => ((5/100663296),(319/312500000))) (entropy_test_sound (shift := 25) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot15 : Attains knots[15].w knots[15].h := by
  change Attains (1/16777216) (379/312500000)
  apply fromPair (q := fun _ => ((1/16777216),(379/312500000))) (entropy_test_sound (shift := 24) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
