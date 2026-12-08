module
public import DistinctCycleLengths.V2K14MidRowSpectra14
public import DistinctCycleLengths.V2K14ReservoirBands

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra14
open V2K14.Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem part0Ledger : part0.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part1Ledger : part1.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part2Ledger : part2.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part3Ledger : part3.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part4Ledger : part4.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part5Ledger : part5.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part6Ledger : part6.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part7Ledger : part7.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part8Ledger : part8.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part9Ledger : part9.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part10Ledger : part10.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part11Ledger : part11.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part12Ledger : part12.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part13Ledger : part13.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part14Ledger : part14.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
private theorem part15Ledger : part15.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by decide +kernel
theorem ledger : bindings.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by
  simp [bindings,part0Ledger,part1Ledger,part2Ledger,part3Ledger,part4Ledger,part5Ledger,part6Ledger,part7Ledger,part8Ledger,part9Ledger,part10Ledger,part11Ledger,part12Ledger,part13Ledger,part14Ledger,part15Ledger]

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra14
