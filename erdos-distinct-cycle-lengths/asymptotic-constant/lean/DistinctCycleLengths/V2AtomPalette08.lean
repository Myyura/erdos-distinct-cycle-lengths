module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom96 : QR := (((21/80),(7063310023987977/8495000000000000)),((21/80),(7063310023987977/8495000000000000)))
theorem usable96 : Usable (pairOf atom96) := by
  have e : pairOf atom96 = (fun _ => ((21/80),(7063310023987977/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom97 : QR := (((43/160),(14342296254193017/16990000000000000)),((43/160),(14342296254193017/16990000000000000)))
theorem usable97 : Usable (pairOf atom97) := by
  have e : pairOf atom97 = (fun _ => ((43/160),(14342296254193017/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom98 : QR := (((11/40),(14555198646953199/16990000000000000)),((11/40),(14555198646953199/16990000000000000)))
theorem usable98 : Usable (pairOf atom98) := by
  have e : pairOf atom98 = (fun _ => ((11/40),(14555198646953199/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom99 : QR := (((9/32),(1845673784807499/2123750000000000)),((9/32),(1845673784807499/2123750000000000)))
theorem usable99 : Usable (pairOf atom99) := by
  have e : pairOf atom99 = (fun _ => ((9/32),(1845673784807499/2123750000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom100 : QR := (((23/80),(2994586279576497/3398000000000000)),((23/80),(2994586279576497/3398000000000000)))
theorem usable100 : Usable (pairOf atom100) := by
  have e : pairOf atom100 = (fun _ => ((23/80),(2994586279576497/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom101 : QR := (((47/160),(3035575926845937/3398000000000000)),((47/160),(3035575926845937/3398000000000000)))
theorem usable101 : Usable (pairOf atom101) := by
  have e : pairOf atom101 = (fun _ => ((47/160),(3035575926845937/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom102 : QR := (((3/10),(15380290163647053/16990000000000000)),((3/10),(15380290163647053/16990000000000000)))
theorem usable102 : Usable (pairOf atom102) := by
  have e : pairOf atom102 = (fun _ => ((3/10),(15380290163647053/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom103 : QR := (((49/160),(15580215862757649/16990000000000000)),((49/160),(15580215862757649/16990000000000000)))
theorem usable103 : Usable (pairOf atom103) := by
  have e : pairOf atom103 = (fun _ => ((49/160),(15580215862757649/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom104 : QR := (((5/16),(15777707449503681/16990000000000000)),((5/16),(15777707449503681/16990000000000000)))
theorem usable104 : Usable (pairOf atom104) := by
  have e : pairOf atom104 = (fun _ => ((5/16),(15777707449503681/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom105 : QR := (((51/160),(3993203403171837/4247500000000000)),((51/160),(3993203403171837/4247500000000000)))
theorem usable105 : Usable (pairOf atom105) := by
  have e : pairOf atom105 = (fun _ => ((51/160),(3993203403171837/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom106 : QR := (((13/40),(4041395282845071/4247500000000000)),((13/40),(4041395282845071/4247500000000000)))
theorem usable106 : Usable (pairOf atom106) := by
  have e : pairOf atom106 = (fun _ => ((13/40),(4041395282845071/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom107 : QR := (((53/160),(8178027492554667/8495000000000000)),((53/160),(8178027492554667/8495000000000000)))
theorem usable107 : Usable (pairOf atom107) := by
  have e : pairOf atom107 = (fun _ => ((53/160),(8178027492554667/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
