module
public import DistinctCycleLengths.V2KernelGraph5719

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r5719_144 : KRow 18 11 := ⟨{0,2,9,11,13,14,15,16,17},0,[(0,7),(16,6),(13,4),(14,8),(17,9),(11,3),(9,5),(15,10),(2,0)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def r5719_145 : KRow 18 11 := ⟨{3,5,9,11,13,14,15,16,17},1,[(3,7),(16,6),(13,4),(14,8),(17,9),(11,3),(9,5),(15,10),(5,1)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def ks5719_12 : List (KRow 18 11) := [r5719_144,r5719_145]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5719_12_valid : ks5719_12.all (KRow.valid g5719 lookup) = true := by decide +kernel
def ks5719_12_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/80),0,(1/80),0,(1/80),(1/80),(1/80),(1/80),(1/80)][e] else #v[(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/80),0,(1/80),0,(1/80),(1/80),(1/80),(1/80),(1/80)][e]
def ks5719_12_height (s : Fin 2) : ℚ := if s=0 then (391057316129439/4247500000000000) else (391057316129439/4247500000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5719_12_loads : ∀ s e, listLoad ks5719_12 s e = ks5719_12_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks5719_12_heights : ∀ s, listHeight ks5719_12 s = ks5719_12_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
