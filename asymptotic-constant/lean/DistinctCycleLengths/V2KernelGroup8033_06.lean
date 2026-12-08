module
public import DistinctCycleLengths.V2KernelGraph8033

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def r8033_72 : KRow 18 10 := ⟨{3,4,6,7,9,10,12,16,17},1,[(3,6),(10,3),(9,4),(12,5),(6,2),(7,7),(16,9),(17,8),(4,1)],(.atom 17),(((1/160),(391057316129439/8495000000000000)),((1/160),(391057316129439/8495000000000000)))⟩
def ks8033_6 : List (KRow 18 10) := [r8033_72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks8033_6_valid : ks8033_6.all (KRow.valid g8033 lookup) = true := by decide +kernel
def ks8033_6_weight (s : Fin 2) (e : Fin 18) : ℚ := if s=0 then #v[0,0,0,(1/160),(1/160),0,(1/160),(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/160),(1/160)][e] else #v[0,0,0,(1/160),(1/160),0,(1/160),(1/160),0,(1/160),(1/160),0,(1/160),0,0,0,(1/160),(1/160)][e]
def ks8033_6_height (s : Fin 2) : ℚ := if s=0 then (391057316129439/8495000000000000) else (391057316129439/8495000000000000)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks8033_6_loads : ∀ s e, listLoad ks8033_6 s e = ks8033_6_weight s e := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem ks8033_6_heights : ∀ s, listHeight ks8033_6 s = ks8033_6_height s := by decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
