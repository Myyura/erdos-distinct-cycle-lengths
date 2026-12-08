module
public import DistinctCycleLengths.V2K14FixedBandTrace
public import DistinctCycleLengths.V2K14MovingHistogramCore
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine

def Trace.groups (a : Trace) := List.ofFn (fun i : Fin a.bands =>
  (⟨((a.band i.val).a,(a.band i.val).b),(a.band i.val).copies⟩ : SlotGroup))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
