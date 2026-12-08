module
public import DistinctCycleLengths.V2K14MidRowSpectra15
public import DistinctCycleLengths.V2K14ReservoirBands

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra15
open V2K14.Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem part0Ledger : part0.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
theorem ledger : bindings.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by
  simp [bindings,part0Ledger]

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra15
