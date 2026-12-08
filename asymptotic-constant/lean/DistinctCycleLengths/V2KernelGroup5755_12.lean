module
public import DistinctCycleLengths.V2KernelGraph5755

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r5755_144 : KRow 18 11 := ⟨{0,2,6,7,14,15,16,17},0,[(0,7),(15,6),(7,2),(6,5),(14,9),(16,8),(17,10),(2,0)],(.atom 22),(((1/80),(1398895327019313/16990000000000000)),((1/80),(1398895327019313/16990000000000000)))⟩
def r5755_145 : KRow 18 11 := ⟨{3,5,6,7,14,15,16,17},1,[(3,7),(15,6),(7,2),(6,5),(14,9),(16,8),(17,10),(5,1)],(.atom 22),(((1/80),(1398895327019313/16990000000000000)),((1/80),(1398895327019313/16990000000000000)))⟩
def r5755_146 : KRow 18 11 := ⟨{0,2,9,10,12,14,15,16,17},0,[(0,7),(15,6),(10,3),(9,4),(12,5),(14,9),(16,8),(17,10),(2,0)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def r5755_147 : KRow 18 11 := ⟨{3,5,9,10,12,14,15,16,17},1,[(3,7),(15,6),(10,3),(9,4),(12,5),(14,9),(16,8),(17,10),(5,1)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def ks5755_12 : List (KRow 18 11) := [r5755_144,r5755_145,r5755_146,r5755_147]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5755_12_valid : ks5755_12.all (KRow.valid g5755 lookup) = true := by decide +kernel
def ks5755_12_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[(3/160),0,(3/160),(3/160),0,(3/160),(1/40),(1/40),0,(1/80),(1/80),0,(1/80),0,(3/80),(3/80),(3/80),(3/80)][e] else #v[(3/160),0,(3/160),(3/160),0,(3/160),(1/40),(1/40),0,(1/80),(1/80),0,(1/80),0,(3/80),(3/80),(3/80),(3/80)][e]
def ks5755_12_height (s : Fin 2) : ℚ := if s=0 then (2181009959278191/8495000000000000) else (2181009959278191/8495000000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5755_12_loads : ∀ s e, listLoad ks5755_12 s e = ks5755_12_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5755_12_heights : ∀ s, listHeight ks5755_12 s = ks5755_12_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
