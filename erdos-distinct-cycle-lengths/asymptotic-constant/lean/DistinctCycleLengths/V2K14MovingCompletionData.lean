module
public import DistinctCycleLengths.V2K14MovingCompletion00
public import DistinctCycleLengths.V2K14MovingCompletion01
public import DistinctCycleLengths.V2K14MovingCompletion02

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingCompletion
open CurrentResidual FixedProfile
set_option maxRecDepth 13000

def data := data00 ++ data01 ++ data02
def rs := rs00 ++ rs01 ++ rs02
theorem layout : data.map Prod.fst = rs := by simp only [data,rs,List.map_append,rs00,rs01,rs02]
theorem good : data.all (fun p => p.2.good p.1) := by simp only [data,List.all_append,good00,good01,good02,Bool.and_self]
theorem valid : rs.all (fun r => decide r.Valid) := by simp only [rs,List.all_append,valid00,valid01,valid02,Bool.and_self]
theorem numeric : totals rs = ⟨20935937273676845818805103727242739544986795469001070554374828819581775040384000000000000000089137835278368,101330991615836159999999999989866900838416383186386499999998036566424678080000000000000000000000000000000,101330991615836159999999999989866900838416384000000000000000000000000000000000000000000000000000000000000⟩ := by
  simp only [rs,totals_append,sum00,sum01,sum02]
  decide +kernel
theorem order : orderedCheck 0 rs 32000493437500000000000000000000 := by
  unfold rs
  apply ordered_append _ order02
  apply ordered_append _ order01
  exact order00

end DistinctCycleLengths.V2K14.Ledger.MovingCompletion
