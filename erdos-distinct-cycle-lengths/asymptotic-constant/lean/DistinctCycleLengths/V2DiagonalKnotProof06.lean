module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot48 : Attains knots[48].w knots[48].h := by
  change Attains (1/8192) (287739/200000000)
  apply fromPair (q := fun _ => ((1/8192),(287739/200000000))) (entropy_test_sound (shift := 13) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot49 : Attains knots[49].w knots[49].h := by
  change Attains (1/6144) (1865671/1000000000)
  apply fromPair (q := fun _ => ((1/6144),(1865671/1000000000))) (entropy_test_sound (shift := 13) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot50 : Attains knots[50].w knots[50].h := by
  change Attains (5/24576) (22810999/10000000000)
  apply fromPair (q := fun _ => ((5/24576),(22810999/10000000000))) (entropy_test_sound (shift := 13) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot51 : Attains knots[51].w knots[51].h := by
  change Attains (1/4096) (13436633/5000000000)
  apply fromPair (q := fun _ => ((1/4096),(13436633/5000000000))) (entropy_test_sound (shift := 12) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot52 : Attains knots[52].w knots[52].h := by
  change Attains (1/3072) (34779243/10000000000)
  apply fromPair (q := fun _ => ((1/3072),(34779243/10000000000))) (entropy_test_sound (shift := 12) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot53 : Attains knots[53].w knots[53].h := by
  change Attains (5/12288) (21227137/5000000000)
  apply fromPair (q := fun _ => ((5/12288),(21227137/5000000000))) (entropy_test_sound (shift := 12) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot54 : Attains knots[54].w knots[54].h := by
  change Attains (1/2048) (3121579/625000000)
  apply fromPair (q := fun _ => ((1/2048),(3121579/625000000))) (entropy_test_sound (shift := 11) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot55 : Attains knots[55].w knots[55].h := by
  change Attains (1/1536) (64490127/10000000000)
  apply fromPair (q := fun _ => ((1/1536),(64490127/10000000000))) (entropy_test_sound (shift := 11) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
