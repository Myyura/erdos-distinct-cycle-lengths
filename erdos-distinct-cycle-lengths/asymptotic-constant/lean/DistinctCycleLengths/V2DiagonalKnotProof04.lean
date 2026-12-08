module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot32 : Attains knots[32].w knots[32].h := by
  change Attains (5/1572864) (504907/10000000000)
  apply fromPair (q := fun _ => ((5/1572864),(504907/10000000000))) (entropy_test_sound (shift := 19) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot33 : Attains knots[33].w knots[33].h := by
  change Attains (1/262144) (299039/5000000000)
  apply fromPair (q := fun _ => ((1/262144),(299039/5000000000))) (entropy_test_sound (shift := 18) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot34 : Attains knots[34].w knots[34].h := by
  change Attains (1/196608) (195251/2500000000)
  apply fromPair (q := fun _ => ((1/196608),(195251/2500000000))) (entropy_test_sound (shift := 18) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot35 : Attains knots[35].w knots[35].h := by
  change Attains (5/786432) (960321/10000000000)
  apply fromPair (q := fun _ => ((5/786432),(960321/10000000000))) (entropy_test_sound (shift := 18) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot36 : Attains knots[36].w knots[36].h := by
  change Attains (1/131072) (568381/5000000000)
  apply fromPair (q := fun _ => ((1/131072),(568381/5000000000))) (entropy_test_sound (shift := 17) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot37 : Attains knots[37].w knots[37].h := by
  change Attains (1/98304) (296563/2000000000)
  apply fromPair (q := fun _ => ((1/98304),(296563/2000000000))) (entropy_test_sound (shift := 17) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot38 : Attains knots[38].w knots[38].h := by
  change Attains (5/393216) (455413/2500000000)
  apply fromPair (q := fun _ => ((5/393216),(455413/2500000000))) (entropy_test_sound (shift := 17) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot39 : Attains knots[39].w knots[39].h := by
  change Attains (1/65536) (134671/625000000)
  apply fromPair (q := fun _ => ((1/65536),(134671/625000000))) (entropy_test_sound (shift := 16) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
