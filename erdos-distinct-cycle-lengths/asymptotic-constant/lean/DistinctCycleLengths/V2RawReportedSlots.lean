module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14MovingHistogramCore

/-! Record only a band's two endpoints and its number of physical cycles. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

def reportedSlots (g : BandGroup) : V2K14.Ledger.SlotGroup := ⟨g.ends,g.indices.length⟩

end DistinctCycleLengths.RawBasis
