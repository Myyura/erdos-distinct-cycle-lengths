module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange84992 : Checked (pieceOK sweep) 84992 85024 :=
  checked_range _ 84992 32 (by decide +kernel)
private theorem signRange85024 : Checked (pieceOK sweep) 85024 85056 :=
  checked_range _ 85024 32 (by decide +kernel)
private theorem signRange85056 : Checked (pieceOK sweep) 85056 85088 :=
  checked_range _ 85056 32 (by decide +kernel)
private theorem signRange85088 : Checked (pieceOK sweep) 85088 85120 :=
  checked_range _ 85088 32 (by decide +kernel)
private theorem signRange85120 : Checked (pieceOK sweep) 85120 85152 :=
  checked_range _ 85120 32 (by decide +kernel)
private theorem signRange85152 : Checked (pieceOK sweep) 85152 85184 :=
  checked_range _ 85152 32 (by decide +kernel)
private theorem signRange85184 : Checked (pieceOK sweep) 85184 85216 :=
  checked_range _ 85184 32 (by decide +kernel)
private theorem signRange85216 : Checked (pieceOK sweep) 85216 85248 :=
  checked_range _ 85216 32 (by decide +kernel)
private theorem signRange85248 : Checked (pieceOK sweep) 85248 85280 :=
  checked_range _ 85248 32 (by decide +kernel)
private theorem signRange85280 : Checked (pieceOK sweep) 85280 85312 :=
  checked_range _ 85280 32 (by decide +kernel)
private theorem signRange85312 : Checked (pieceOK sweep) 85312 85344 :=
  checked_range _ 85312 32 (by decide +kernel)
private theorem signRange85344 : Checked (pieceOK sweep) 85344 85376 :=
  checked_range _ 85344 32 (by decide +kernel)
private theorem signRange85376 : Checked (pieceOK sweep) 85376 85408 :=
  checked_range _ 85376 32 (by decide +kernel)
private theorem signRange85408 : Checked (pieceOK sweep) 85408 85440 :=
  checked_range _ 85408 32 (by decide +kernel)
private theorem signRange85440 : Checked (pieceOK sweep) 85440 85472 :=
  checked_range _ 85440 32 (by decide +kernel)
private theorem signRange85472 : Checked (pieceOK sweep) 85472 85504 :=
  checked_range _ 85472 32 (by decide +kernel)
private theorem signRange85504 : Checked (pieceOK sweep) 85504 85536 :=
  checked_range _ 85504 32 (by decide +kernel)
private theorem signRange85536 : Checked (pieceOK sweep) 85536 85568 :=
  checked_range _ 85536 32 (by decide +kernel)
private theorem signRange85568 : Checked (pieceOK sweep) 85568 85600 :=
  checked_range _ 85568 32 (by decide +kernel)
private theorem signRange85600 : Checked (pieceOK sweep) 85600 85632 :=
  checked_range _ 85600 32 (by decide +kernel)
private theorem signRange85632 : Checked (pieceOK sweep) 85632 85664 :=
  checked_range _ 85632 32 (by decide +kernel)
private theorem signRange85664 : Checked (pieceOK sweep) 85664 85696 :=
  checked_range _ 85664 32 (by decide +kernel)
private theorem signRange85696 : Checked (pieceOK sweep) 85696 85728 :=
  checked_range _ 85696 32 (by decide +kernel)
private theorem signRange85728 : Checked (pieceOK sweep) 85728 85760 :=
  checked_range _ 85728 32 (by decide +kernel)
private theorem signRange85760 : Checked (pieceOK sweep) 85760 85792 :=
  checked_range _ 85760 32 (by decide +kernel)
private theorem signRange85792 : Checked (pieceOK sweep) 85792 85824 :=
  checked_range _ 85792 32 (by decide +kernel)
private theorem signRange85824 : Checked (pieceOK sweep) 85824 85856 :=
  checked_range _ 85824 32 (by decide +kernel)
private theorem signRange85856 : Checked (pieceOK sweep) 85856 85888 :=
  checked_range _ 85856 32 (by decide +kernel)
private theorem signRange85888 : Checked (pieceOK sweep) 85888 85920 :=
  checked_range _ 85888 32 (by decide +kernel)
private theorem signRange85920 : Checked (pieceOK sweep) 85920 85952 :=
  checked_range _ 85920 32 (by decide +kernel)
private theorem signRange85952 : Checked (pieceOK sweep) 85952 85984 :=
  checked_range _ 85952 32 (by decide +kernel)
private theorem signRange85984 : Checked (pieceOK sweep) 85984 86016 :=
  checked_range _ 85984 32 (by decide +kernel)
theorem signBlock83 : Checked (pieceOK sweep) 84992 86016 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange84992 signRange85024) (Sweep.Checked.join signRange85056 signRange85088)) (Sweep.Checked.join (Sweep.Checked.join signRange85120 signRange85152) (Sweep.Checked.join signRange85184 signRange85216))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange85248 signRange85280) (Sweep.Checked.join signRange85312 signRange85344)) (Sweep.Checked.join (Sweep.Checked.join signRange85376 signRange85408) (Sweep.Checked.join signRange85440 signRange85472)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange85504 signRange85536) (Sweep.Checked.join signRange85568 signRange85600)) (Sweep.Checked.join (Sweep.Checked.join signRange85632 signRange85664) (Sweep.Checked.join signRange85696 signRange85728))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange85760 signRange85792) (Sweep.Checked.join signRange85824 signRange85856)) (Sweep.Checked.join (Sweep.Checked.join signRange85888 signRange85920) (Sweep.Checked.join signRange85952 signRange85984)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
