module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom72 : QR := (((309929471604323718022816868113059827311794948963719169548133448157/2000000000000000000000000000000000000000000000000000000000000000000),(484496020340633349436052261065769642122676307543774583287709532177/1200000000000000000000000000000000000000000000000000000000000000000)),((269165228839765363794634032075482837475883608396950199268133448157/2000000000000000000000000000000000000000000000000000000000000000000),(662559584013719106289505443982608645916302002331516412207709532177/1200000000000000000000000000000000000000000000000000000000000000000)))
theorem usable72 : Usable (pairOf atom72) := by
  rw [show pairOf atom72 = (fun s => rationalWord s [1,1,1]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom73 : QR := (((5/32),(4977763971750531/8495000000000000)),((5/32),(4977763971750531/8495000000000000)))
theorem usable73 : Usable (pairOf atom73) := by
  have e : pairOf atom73 = (fun _ => ((5/32),(4977763971750531/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom74 : QR := (((31931921109990255807399146358239124318079427/200000000000000000000000000000000000000000000),(153817398123883692754368954080540351173588207/300000000000000000000000000000000000000000000)),((24084710146059799900159693360198404318079427/200000000000000000000000000000000000000000000),(150905272007987170261957066047758831173588207/300000000000000000000000000000000000000000000)))
theorem usable74 : Usable (pairOf atom74) := by
  rw [show pairOf atom74 = (fun s => rationalWord s [1,3]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom75 : QR := (((3232613843908294124507/20000000000000000000000),(24115674691690353997937/60000000000000000000000)),((3543363769148294124507/20000000000000000000000),(40640509784530353997937/60000000000000000000000)))
theorem usable75 : Usable (pairOf atom75) := by
  rw [show pairOf atom75 = (fun s => rationalWord s [2]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom76 : QR := (((13/80),(5116065876595071/8495000000000000)),((13/80),(5116065876595071/8495000000000000)))
theorem usable76 : Usable (pairOf atom76) := by
  have e : pairOf atom76 = (fun _ => ((13/80),(5116065876595071/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom77 : QR := (((27/160),(2100829476825909/3398000000000000)),((27/160),(2100829476825909/3398000000000000)))
theorem usable77 : Usable (pairOf atom77) := by
  have e : pairOf atom77 = (fun _ => ((27/160),(2100829476825909/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom78 : QR := (((6767386156091705875493/40000000000000000000000),(67259314536900593387737/120000000000000000000000)),((6456636230851705875493/40000000000000000000000),(73837390565740593387737/120000000000000000000000)))
theorem usable78 : Usable (pairOf atom78) := by
  rw [show pairOf atom78 = (fun s => rationalWord s [0,1]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom79 : QR := (((7/40),(5385872424068577/8495000000000000)),((7/40),(5385872424068577/8495000000000000)))
theorem usable79 : Usable (pairOf atom79) := by
  have e : pairOf atom79 = (fun _ => ((7/40),(5385872424068577/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom80 : QR := (((29/160),(11035082005273323/16990000000000000)),((29/160),(11035082005273323/16990000000000000)))
theorem usable80 : Usable (pairOf atom80) := by
  have e : pairOf atom80 = (fun _ => ((29/160),(11035082005273323/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom81 : QR := (((3/16),(5647152910992813/8495000000000000)),((3/16),(5647152910992813/8495000000000000)))
theorem usable81 : Usable (pairOf atom81) := by
  have e : pairOf atom81 = (fun _ => ((3/16),(5647152910992813/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom82 : QR := (((31/160),(11549553461314029/16990000000000000)),((31/160),(11549553461314029/16990000000000000)))
theorem usable82 : Usable (pairOf atom82) := by
  have e : pairOf atom82 = (fun _ => ((31/160),(11549553461314029/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom83 : QR := (((1/5),(737559577019313/1061875000000000)),((1/5),(737559577019313/1061875000000000)))
theorem usable83 : Usable (pairOf atom83) := by
  have e : pairOf atom83 = (fun _ => ((1/5),(737559577019313/1061875000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
