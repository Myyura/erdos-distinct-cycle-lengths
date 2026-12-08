module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom108 : QR := (((27/80),(16544278455760647/16990000000000000)),((27/80),(16544278455760647/16990000000000000)))
theorem usable108 : Usable (pairOf atom108) := by
  have e : pairOf atom108 = (fun _ => ((27/80),(16544278455760647/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom109 : QR := (((6767386156091705875493/20000000000000000000000),(17908180741572393878917/20000000000000000000000)),((6456636230851705875493/20000000000000000000000),(20308039368012393878917/20000000000000000000000)))
theorem usable109 : Usable (pairOf atom109) := by
  rw [show pairOf atom109 = (fun s => rationalWord s [1]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom110 : QR := (((11/32),(16730293221907407/16990000000000000)),((11/32),(16730293221907407/16990000000000000)))
theorem usable110 : Usable (pairOf atom110) := by
  have e : pairOf atom110 = (fun _ => ((11/32),(16730293221907407/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom111 : QR := (((7/20),(4228534861568577/4247500000000000)),((7/20),(4228534861568577/4247500000000000)))
theorem usable111 : Usable (pairOf atom111) := by
  have e : pairOf atom111 = (fun _ => ((7/20),(4228534861568577/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom112 : QR := (((57/160),(8547927928490907/8495000000000000)),((57/160),(8547927928490907/8495000000000000)))
theorem usable112 : Usable (pairOf atom112) := by
  have e : pairOf atom112 = (fun _ => ((57/160),(8547927928490907/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom113 : QR := (((29/80),(8637739911523323/8495000000000000)),((29/80),(8637739911523323/8495000000000000)))
theorem usable113 : Usable (pairOf atom113) := by
  have e : pairOf atom113 = (fun _ => ((29/80),(8637739911523323/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom114 : QR := (((59/160),(3490609484941983/3398000000000000)),((59/160),(3490609484941983/3398000000000000)))
theorem usable114 : Usable (pairOf atom114) := by
  have e : pairOf atom114 = (fun _ => ((59/160),(3490609484941983/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom115 : QR := (((3/8),(4407148379742813/4247500000000000)),((3/8),(4407148379742813/4247500000000000)))
theorem usable115 : Usable (pairOf atom115) := by
  have e : pairOf atom115 = (fun _ => ((3/8),(4407148379742813/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom116 : QR := (((61/160),(3560430360152979/3398000000000000)),((61/160),(3560430360152979/3398000000000000)))
theorem usable116 : Usable (pairOf atom116) := by
  have e : pairOf atom116 = (fun _ => ((61/160),(3560430360152979/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom117 : QR := (((31/80),(3594750972025923/3398000000000000)),((31/80),(3594750972025923/3398000000000000)))
theorem usable117 : Usable (pairOf atom117) := by
  have e : pairOf atom117 = (fun _ => ((31/80),(3594750972025923/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom118 : QR := (((63/160),(18143434235665197/16990000000000000)),((63/160),(18143434235665197/16990000000000000)))
theorem usable118 : Usable (pairOf atom118) := by
  have e : pairOf atom118 = (fun _ => ((63/160),(18143434235665197/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom119 : QR := (((2/5),(18311220464619573/16990000000000000)),((2/5),(18311220464619573/16990000000000000)))
theorem usable119 : Usable (pairOf atom119) := by
  have e : pairOf atom119 = (fun _ => ((2/5),(18311220464619573/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
