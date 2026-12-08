module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom120 : QR := (((13/32),(18477143129840157/16990000000000000)),((13/32),(18477143129840157/16990000000000000)))
theorem usable120 : Usable (pairOf atom120) := by
  have e : pairOf atom120 = (fun _ => ((13/32),(18477143129840157/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom121 : QR := (((33/80),(1864123090381359/1699000000000000)),((33/80),(1864123090381359/1699000000000000)))
theorem usable121 : Usable (pairOf atom121) := by
  have e : pairOf atom121 = (fun _ => ((33/80),(1864123090381359/1699000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom122 : QR := (((67/160),(18803511590067927/16990000000000000)),((67/160),(18803511590067927/16990000000000000)))
theorem usable122 : Usable (pairOf atom122) := by
  have e : pairOf atom122 = (fun _ => ((67/160),(18803511590067927/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom123 : QR := (((17/40),(4741003040519349/4247500000000000)),((17/40),(4741003040519349/4247500000000000)))
theorem usable123 : Usable (pairOf atom123) := by
  have e : pairOf atom123 = (fun _ => ((17/40),(4741003040519349/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom124 : QR := (((69/160),(9561379399950861/8495000000000000)),((69/160),(9561379399950861/8495000000000000)))
theorem usable124 : Usable (pairOf atom124) := by
  have e : pairOf atom124 = (fun _ => ((69/160),(9561379399950861/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom125 : QR := (((7/16),(1204986057791229/1061875000000000)),((7/16),(1204986057791229/1061875000000000)))
theorem usable125 : Usable (pairOf atom125) := by
  have e : pairOf atom125 = (fun _ => ((7/16),(1204986057791229/1061875000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom126 : QR := (((71/160),(1214693201943549/1061875000000000)),((71/160),(1214693201943549/1061875000000000)))
theorem usable126 : Usable (pairOf atom126) := by
  have e : pairOf atom126 = (fun _ => ((71/160),(1214693201943549/1061875000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom127 : QR := (((9/20),(2448590714780931/2123750000000000)),((9/20),(2448590714780931/2123750000000000)))
theorem usable127 : Usable (pairOf atom127) := by
  have e : pairOf atom127 = (fun _ => ((9/20),(2448590714780931/2123750000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom128 : QR := (((73/160),(19740703718443293/16990000000000000)),((73/160),(19740703718443293/16990000000000000)))
theorem usable128 : Usable (pairOf atom128) := by
  have e : pairOf atom128 = (fun _ => ((73/160),(19740703718443293/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom129 : QR := (((37/80),(3978209584944531/3398000000000000)),((37/80),(3978209584944531/3398000000000000)))
theorem usable129 : Usable (pairOf atom129) := by
  have e : pairOf atom129 = (fun _ => ((37/80),(3978209584944531/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom130 : QR := (((15/32),(156560784505713/132734375000000)),((15/32),(156560784505713/132734375000000)))
theorem usable130 : Usable (pairOf atom130) := by
  have e : pairOf atom130 = (fun _ => ((15/32),(156560784505713/132734375000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

def atom131 : QR := (((19/40),(20186922685277691/16990000000000000)),((19/40),(20186922685277691/16990000000000000)))
theorem usable131 : Usable (pairOf atom131) := by
  have e : pairOf atom131 = (fun _ => ((19/40),(20186922685277691/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 2) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
