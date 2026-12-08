module
public import DistinctCycleLengths.V2KernelGraph5750

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r5750_132 : KRow 18 11 := ⟨{3,5,6,8,13,14,16,17},1,[(3,7),(6,2),(8,9),(17,5),(16,8),(13,4),(14,10),(5,1)],(.atom 22),(((1/80),(1398895327019313/16990000000000000)),((1/80),(1398895327019313/16990000000000000)))⟩
def r5750_133 : KRow 18 11 := ⟨{10,11,13,14,16,17},3,[(10,9),(17,5),(16,8),(13,4),(14,10),(11,3)],(.atom 29),(((1/32),(2950839374999481/16990000000000000)),((1/32),(2950839374999481/16990000000000000)))⟩
def ks5750_11 : List (KRow 18 11) := [r5750_132,r5750_133]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5750_11_valid : ks5750_11.all (KRow.valid g5750 lookup) = true := by decide +kernel
def ks5750_11_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[0,0,0,(1/80),0,(1/80),(1/80),0,(1/80),0,(1/32),(1/32),0,(7/160),(7/160),0,(7/160),(7/160)][e] else #v[0,0,0,(1/80),0,(1/80),(1/80),0,(1/80),0,(1/32),(1/32),0,(7/160),(7/160),0,(7/160),(7/160)][e]
def ks5750_11_height (s : Fin 2) : ℚ := if s=0 then (2174867351009397/8495000000000000) else (2174867351009397/8495000000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5750_11_loads : ∀ s e, listLoad ks5750_11 s e = ks5750_11_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5750_11_heights : ∀ s, listHeight ks5750_11 s = ks5750_11_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
