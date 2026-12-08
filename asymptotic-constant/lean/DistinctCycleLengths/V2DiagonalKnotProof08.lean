module
public import DistinctCycleLengths.V2DiagonalKnotData
public import DistinctCycleLengths.V2AtomPalette

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot64 : Attains knots[64].w knots[64].h := by
  change Attains (1/256) (308331657/10000000000)
  apply fromPair (q := fun _ => ((1/256),(308331657/10000000000))) (entropy_test_sound (shift := 8) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot65 : Attains knots[65].w knots[65].h := by
  change Attains (1/192) (394280403/10000000000)
  apply fromPair (q := fun _ => ((1/192),(394280403/10000000000))) (entropy_test_sound (shift := 8) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot66 : Attains knots[66].w knots[66].h := by
  change Attains (1/160) (460338217/10000000000)
  apply fromPair (q := pairOf ((.blend 0 (.blend (2049008019409974238646496332029459838022163/55828922068715852470462992664058919676044326) (.atom 39) (.atom 1)) (.atom 17) : MixCode).value lookup)) ((.blend 0 (.blend (2049008019409974238646496332029459838022163/55828922068715852470462992664058919676044326) (.atom 39) (.atom 1)) (.atom 17) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot67 : Attains knots[67].w knots[67].h := by
  change Attains (5/768) (29783377/625000000)
  apply fromPair (q := fun _ => ((5/768),(29783377/625000000))) (entropy_test_sound (shift := 8) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot68 : Attains knots[68].w knots[68].h := by
  change Attains (1/128) (138960751/2500000000)
  apply fromPair (q := fun _ => ((1/128),(138960751/2500000000))) (entropy_test_sound (shift := 7) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot69 : Attains knots[69].w knots[69].h := by
  change Attains (1/96) (353733529/5000000000)
  apply fromPair (q := fun _ => ((1/96),(353733529/5000000000))) (entropy_test_sound (shift := 7) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot70 : Attains knots[70].w knots[70].h := by
  change Attains (1/80) (164672787/2000000000)
  apply fromPair (q := pairOf ((.blend 0 (.atom 17) (.atom 22) : MixCode).value lookup)) ((.blend 0 (.atom 17) (.atom 22) : MixCode).sound lookup lookup_valid (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot71 : Attains knots[71].w knots[71].h := by
  change Attains (5/384) (851700877/10000000000)
  apply fromPair (q := fun _ => ((5/384),(851700877/10000000000))) (entropy_test_sound (shift := 7) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
