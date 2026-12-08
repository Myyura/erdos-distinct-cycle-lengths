module
public import DistinctCycleLengths.V2KernelGraph5585

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r5585_144 : KRow 18 11 := ⟨{0,2,9,11,12,13,15,16,17},0,[(0,7),(13,4),(12,5),(15,9),(17,8),(16,6),(9,3),(11,10),(2,0)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def r5585_145 : KRow 18 11 := ⟨{3,5,10,11,12,13,15,16,17},1,[(3,6),(16,8),(17,9),(15,5),(12,4),(13,7),(10,3),(11,10),(5,1)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def ks5585_12 : List (KRow 18 11) := [r5585_144,r5585_145]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5585_12_valid : ks5585_12.all (KRow.valid g5585 lookup) = true := by decide +kernel
def ks5585_12_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/160),(1/160),(1/80),(1/80),(1/80),0,(1/80),(1/80),(1/80)][e] else #v[(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/160),(1/160),(1/80),(1/80),(1/80),0,(1/80),(1/80),(1/80)][e]
def ks5585_12_height (s : Fin 2) : ℚ := if s=0 then (391057316129439/4247500000000000) else (391057316129439/4247500000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5585_12_loads : ∀ s e, listLoad ks5585_12 s e = ks5585_12_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5585_12_heights : ∀ s, listHeight ks5585_12 s = ks5585_12_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
