module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot16 : Attains knots[16].w knots[16].h := by
  change Attains (1/12582912) (7957/5000000000)
  apply fromPair (q := fun _ => ((1/12582912),(7957/5000000000))) (entropy_test_sound (shift := 24) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot17 : Attains knots[17].w knots[17].h := by
  change Attains (5/50331648) (4911/2500000000)
  apply fromPair (q := fun _ => ((5/50331648),(4911/2500000000))) (entropy_test_sound (shift := 24) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot18 : Attains knots[18].w knots[18].h := by
  change Attains (1/8388608) (23329/10000000000)
  apply fromPair (q := fun _ => ((1/8388608),(23329/10000000000))) (entropy_test_sound (shift := 23) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot19 : Attains knots[19].w knots[19].h := by
  change Attains (1/6291456) (239/78125000)
  apply fromPair (q := fun _ => ((1/6291456),(239/78125000))) (entropy_test_sound (shift := 23) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot20 : Attains knots[20].w knots[20].h := by
  change Attains (5/25165824) (18871/5000000000)
  apply fromPair (q := fun _ => ((5/25165824),(18871/5000000000))) (entropy_test_sound (shift := 23) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot21 : Attains knots[21].w knots[21].h := by
  change Attains (1/4194304) (44803/10000000000)
  apply fromPair (q := fun _ => ((1/4194304),(44803/10000000000))) (entropy_test_sound (shift := 22) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot22 : Attains knots[22].w knots[22].h := by
  change Attains (1/3145728) (5871/1000000000)
  apply fromPair (q := fun _ => ((1/3145728),(5871/1000000000))) (entropy_test_sound (shift := 22) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot23 : Attains knots[23].w knots[23].h := by
  change Attains (5/12582912) (72393/10000000000)
  apply fromPair (q := fun _ => ((5/12582912),(72393/10000000000))) (entropy_test_sound (shift := 22) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
