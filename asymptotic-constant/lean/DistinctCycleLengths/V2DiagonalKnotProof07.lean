module
public import DistinctCycleLengths.V2DiagonalKnotData

/-! Generated rational certificates for the diagonal C8 catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section
theorem knot56 : Attains knots[56].w knots[56].h := by
  change Attains (5/6144) (785731/100000000)
  apply fromPair (q := fun _ => ((5/6144),(785731/100000000))) (entropy_test_sound (shift := 11) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot57 : Attains knots[57].w knots[57].h := by
  change Attains (1/1024) (92287991/10000000000)
  apply fromPair (q := fun _ => ((1/1024),(92287991/10000000000))) (entropy_test_sound (shift := 10) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot58 : Attains knots[58].w knots[58].h := by
  change Attains (1/768) (118843537/10000000000)
  apply fromPair (q := fun _ => ((1/768),(118843537/10000000000))) (entropy_test_sound (shift := 10) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot59 : Attains knots[59].w knots[59].h := by
  change Attains (5/3072) (18059413/1250000000)
  apply fromPair (q := fun _ => ((5/3072),(18059413/1250000000))) (entropy_test_sound (shift := 10) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot60 : Attains knots[60].w knots[60].h := by
  change Attains (1211603/625000000) (42067799/2500000000)
  apply fromPair (q := fun _ => ((1211603/625000000),(42067799/2500000000))) (entropy_test_sound (shift := 10) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot61 : Attains knots[61].w knots[61].h := by
  change Attains (1/512) (84685453/5000000000)
  apply fromPair (q := fun _ => ((1/512),(84685453/5000000000))) (entropy_test_sound (shift := 9) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot62 : Attains knots[62].w knots[62].h := by
  change Attains (1/384) (108706819/5000000000)
  apply fromPair (q := fun _ => ((1/384),(108706819/5000000000))) (entropy_test_sound (shift := 9) (by decide +kernel))
  · decide +kernel
  · decide +kernel

theorem knot63 : Attains knots[63].w knots[63].h := by
  change Attains (5/1536) (65902203/2500000000)
  apply fromPair (q := fun _ => ((5/1536),(65902203/2500000000))) (entropy_test_sound (shift := 9) (by decide +kernel))
  · decide +kernel
  · decide +kernel


end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
