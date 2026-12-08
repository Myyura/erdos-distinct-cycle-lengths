module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot0 : Attains knots[0].w knots[0].h := by
  change Attains 0 0
  apply fromPair (q := fun _ => (0,0)) (real_zero)
  · decide +kernel
  · decide +kernel

theorem knot1 : Attains knots[1].w knots[1].h := by
  change Attains (1/536870912) (9/200000000)
  apply fromPair (q := fun _ => ((1/536870912),(9/200000000))) (entropy_test_sound (shift := 29) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot2 : Attains knots[2].w knots[2].h := by
  change Attains (1/402653184) (593/10000000000)
  apply fromPair (q := fun _ => ((1/402653184),(593/10000000000))) (entropy_test_sound (shift := 29) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot3 : Attains knots[3].w knots[3].h := by
  change Attains (1/268435456) (873/10000000000)
  apply fromPair (q := fun _ => ((1/268435456),(873/10000000000))) (entropy_test_sound (shift := 28) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot4 : Attains knots[4].w knots[4].h := by
  change Attains (1/201326592) (287/2500000000)
  apply fromPair (q := fun _ => ((1/201326592),(287/2500000000))) (entropy_test_sound (shift := 28) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot5 : Attains knots[5].w knots[5].h := by
  change Attains (5/805306368) (71/500000000)
  apply fromPair (q := fun _ => ((5/805306368),(71/500000000))) (entropy_test_sound (shift := 28) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot6 : Attains knots[6].w knots[6].h := by
  change Attains (1/134217728) (1689/10000000000)
  apply fromPair (q := fun _ => ((1/134217728),(1689/10000000000))) (entropy_test_sound (shift := 27) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot7 : Attains knots[7].w knots[7].h := by
  change Attains (1/100663296) (111/500000000)
  apply fromPair (q := fun _ => ((1/100663296),(111/500000000))) (entropy_test_sound (shift := 27) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
