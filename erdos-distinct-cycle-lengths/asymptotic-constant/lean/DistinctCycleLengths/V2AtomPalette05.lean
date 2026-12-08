module
public import DistinctCycleLengths.V2KernelTable

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section

def atom60 : QR := (((21876346175255384274451214282584062382006951/200000000000000000000000000000000000000000000),(16186001260456980891291976555946965308575909/60000000000000000000000000000000000000000000)),((22878210890970135828180651278870702382006951/200000000000000000000000000000000000000000000),(29525161354447786229501030203370725308575909/60000000000000000000000000000000000000000000)))
theorem usable60 : Usable (pairOf atom60) := by
  rw [show pairOf atom60 = (fun s => rationalWord s [1,2]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom61 : QR := (((22264255542864525658188303401263433279340721/200000000000000000000000000000000000000000000),(126802508614830760669216014493899450143760059/300000000000000000000000000000000000000000000)),((13914583475043648590419494153422873279340721/200000000000000000000000000000000000000000000),(98728393730586643524804018861879210143760059/300000000000000000000000000000000000000000000)))
theorem usable61 : Usable (pairOf atom61) := by
  rw [show pairOf atom61 = (fun s => rationalWord s [3,3]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom62 : QR := (((9/80),(3936596152280931/8495000000000000)),((9/80),(3936596152280931/8495000000000000)))
theorem usable62 : Usable (pairOf atom62) := by
  have e : pairOf atom62 = (fun _ => ((9/80),(3936596152280931/8495000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 4) (by decide +kernel)

def atom63 : QR := (((45797515385661674480478785717415937617993049/400000000000000000000000000000000000000000000),(2356064345176357591277376209929436878177751/6250000000000000000000000000000000000000000)),((41688151417546922926749348721129297617993049/400000000000000000000000000000000000000000000),(2794795979485146216574240405928076878177751/6250000000000000000000000000000000000000000)))
theorem usable63 : Usable (pairOf atom63) := by
  rw [show pairOf atom63 = (fun s => rationalWord s [0,1,1]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom64 : QR := (((4718501408589863466439/40000000000000000000000),(11036895799076832936043/24000000000000000000000)),((3730225660069863466439/40000000000000000000000),(9769698199836832936043/24000000000000000000000)))
theorem usable64 : Usable (pairOf atom64) := by
  rw [show pairOf atom64 = (fun s => rationalWord s [0,3]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom65 : QR := (((19/160),(1637615096763651/3398000000000000)),((19/160),(1637615096763651/3398000000000000)))
theorem usable65 : Usable (pairOf atom65) := by
  have e : pairOf atom65 = (fun _ => ((19/160),(1637615096763651/3398000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 4) (by decide +kernel)

def atom66 : QR := (((1/8),(1/2)),((1/8),(1/2)))
theorem usable66 : Usable (pairOf atom66) := by
  rw [show pairOf atom66 = (fun s => rationalWord s [0,0]) from funext (fun s => by cases s <;> decide +kernel)]
  exact real_word _

def atom67 : QR := (((1/8),(8496678749999481/16990000000000000)),((1/8),(8496678749999481/16990000000000000)))
theorem usable67 : Usable (pairOf atom67) := by
  have e : pairOf atom67 = (fun _ => ((1/8),(8496678749999481/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom68 : QR := (((21/160),(8799316367737977/16990000000000000)),((21/160),(8799316367737977/16990000000000000)))
theorem usable68 : Usable (pairOf atom68) := by
  have e : pairOf atom68 = (fun _ => ((21/160),(8799316367737977/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom69 : QR := (((11/80),(9096272635975821/16990000000000000)),((11/80),(9096272635975821/16990000000000000)))
theorem usable69 : Usable (pairOf atom69) := by
  have e : pairOf atom69 = (fun _ => ((11/80),(9096272635975821/16990000000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom70 : QR := (((23/160),(36671117110119/66367187500000)),((23/160),(36671117110119/66367187500000)))
theorem usable70 : Usable (pairOf atom70) := by
  have e : pairOf atom70 = (fun _ => ((23/160),(36671117110119/66367187500000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

def atom71 : QR := (((3/20),(2418538082955687/4247500000000000)),((3/20),(2418538082955687/4247500000000000)))
theorem usable71 : Usable (pairOf atom71) := by
  have e : pairOf atom71 = (fun _ => ((3/20),(2418538082955687/4247500000000000))) := funext (fun s => by cases s <;> rfl)
  rw [e]; exact entropy_test_sound (shift := 3) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
