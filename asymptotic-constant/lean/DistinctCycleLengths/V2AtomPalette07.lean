module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom84 : QR := (((33/160),(2409725084131359/3398000000000000)),((33/160),(2409725084131359/3398000000000000)))
theorem usable84 : Usable (pairOf atom84) := by
  have e : pairOf atom84 = (fun _ => ((33/160),(2409725084131359/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom85 : QR := (((17/80),(6146341509269349/8495000000000000)),((17/80),(6146341509269349/8495000000000000)))
theorem usable85 : Usable (pairOf atom85) := by
  have e : pairOf atom85 = (fun _ => ((17/80),(6146341509269349/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom86 : QR := (((7/32),(1566654046072479/2123750000000000)),((7/32),(1566654046072479/2123750000000000)))
theorem usable86 : Usable (pairOf atom86) := by
  have e : pairOf atom86 = (fun _ => ((7/32),(1566654046072479/2123750000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom87 : QR := (((9/40),(3192593433530931/4247500000000000)),((9/40),(3192593433530931/4247500000000000)))
theorem usable87 : Usable (pairOf atom87) := by
  have e : pairOf atom87 = (fun _ => ((9/40),(3192593433530931/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom88 : QR := (((45797515385661674480478785717415937617993049/200000000000000000000000000000000000000000000),(180384661751268654282149330435810002687071047/300000000000000000000000000000000000000000000)),((41688151417546922926749348721129297617993049/200000000000000000000000000000000000000000000),(226612262613027113864377730247966082687071047/300000000000000000000000000000000000000000000)))
theorem usable88 : Usable (pairOf atom88) := by
  rw [show pairOf atom88 = (fun s => rationalWord s [1,1]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom89 : QR := (((37/160),(13004201806110549/16990000000000000)),((37/160),(13004201806110549/16990000000000000)))
theorem usable89 : Usable (pairOf atom89) := by
  have e : pairOf atom89 = (fun _ => ((37/160),(13004201806110549/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom90 : QR := (((4718501408589863466439/20000000000000000000000),(15249158726068145915779/20000000000000000000000)),((3730225660069863466439/20000000000000000000000),(13796013226348145915779/20000000000000000000000)))
theorem usable90 : Usable (pairOf atom90) := by
  rw [show pairOf atom90 = (fun s => rationalWord s [3]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom91 : QR := (((19/80),(13234806155138067/16990000000000000)),((19/80),(13234806155138067/16990000000000000)))
theorem usable91 : Usable (pairOf atom91) := by
  have e : pairOf atom91 = (fun _ => ((19/80),(13234806155138067/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom92 : QR := (((39/160),(13462271635873689/16990000000000000)),((39/160),(13462271635873689/16990000000000000)))
theorem usable92 : Usable (pairOf atom92) := by
  have e : pairOf atom92 = (fun _ => ((39/160),(13462271635873689/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom93 : QR := (((1/4),(6843339374999481/8495000000000000)),((1/4),(6843339374999481/8495000000000000)))
theorem usable93 : Usable (pairOf atom93) := by
  have e : pairOf atom93 = (fun _ => ((1/4),(6843339374999481/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom94 : QR := (((1/4),(5/6)),((1/4),(5/6)))
theorem usable94 : Usable (pairOf atom94) := by
  rw [show pairOf atom94 = (fun s => rationalWord s [0]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom95 : QR := (((41/160),(6954051986394381/8495000000000000)),((41/160),(6954051986394381/8495000000000000)))
theorem usable95 : Usable (pairOf atom95) := by
  have e : pairOf atom95 = (fun _ => ((41/160),(6954051986394381/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
