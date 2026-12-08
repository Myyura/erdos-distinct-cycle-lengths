module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom132 : QR := (((77/160),(20332495655562231/16990000000000000)),((77/160),(20332495655562231/16990000000000000)))
theorem usable132 : Usable (pairOf atom132) := by
  have e : pairOf atom132 = (fun _ => ((77/160),(20332495655562231/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom133 : QR := (((39/80),(10238259854623689/8495000000000000)),((39/80),(10238259854623689/8495000000000000)))
theorem usable133 : Usable (pairOf atom133) := by
  have e : pairOf atom133 = (fun _ => ((39/80),(10238259854623689/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom134 : QR := (((79/160),(20619014705324739/16990000000000000)),((79/160),(20619014705324739/16990000000000000)))
theorem usable134 : Usable (pairOf atom134) := by
  have e : pairOf atom134 = (fun _ => ((79/160),(20619014705324739/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom135 : QR := (((1/2),(20759999999999481/16990000000000000)),((1/2),(20759999999999481/16990000000000000)))
theorem usable135 : Usable (pairOf atom135) := by
  have e : pairOf atom135 = (fun _ => ((1/2),(20759999999999481/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 1) (by decide +kernel)

def atom136 : QR := (((1/2),(4/3)),((1/2),(4/3)))
theorem usable136 : Usable (pairOf atom136) := by
  rw [show pairOf atom136 = (fun s => rationalWord s []) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
