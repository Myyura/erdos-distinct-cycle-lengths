module
public import DistinctCycleLengths.V2KernelGraph5544

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r5544_144 : KRow 18 11 := ⟨{0,2,6,8,12,13,16,17},0,[(0,7),(16,8),(17,9),(13,4),(12,5),(6,2),(8,10),(2,0)],(.atom 22),(((1/80),(1398895327019313/16990000000000000)),((1/80),(1398895327019313/16990000000000000)))⟩
def ks5544_12 : List (KRow 18 11) := [r5544_144]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5544_12_valid : ks5544_12.all (KRow.valid g5544 lookup) = true := by decide +kernel
def ks5544_12_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[(1/80),0,(1/80),0,0,0,(1/80),0,(1/80),0,0,0,(1/80),(1/80),0,0,(1/80),(1/80)][e] else #v[(1/80),0,(1/80),0,0,0,(1/80),0,(1/80),0,0,0,(1/80),(1/80),0,0,(1/80),(1/80)][e]
def ks5544_12_height (s : Fin 2) : ℚ := if s=0 then (1398895327019313/16990000000000000) else (1398895327019313/16990000000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5544_12_loads : ∀ s e, listLoad ks5544_12 s e = ks5544_12_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5544_12_heights : ∀ s, listHeight ks5544_12 s = ks5544_12_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
