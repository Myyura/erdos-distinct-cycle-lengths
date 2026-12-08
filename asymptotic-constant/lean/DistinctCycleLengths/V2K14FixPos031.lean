module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange31744 : Checked (pieceOK sweep) 31744 31776 :=
  checked_range _ 31744 32 (by decide +kernel)
private theorem signRange31776 : Checked (pieceOK sweep) 31776 31808 :=
  checked_range _ 31776 32 (by decide +kernel)
private theorem signRange31808 : Checked (pieceOK sweep) 31808 31840 :=
  checked_range _ 31808 32 (by decide +kernel)
private theorem signRange31840 : Checked (pieceOK sweep) 31840 31872 :=
  checked_range _ 31840 32 (by decide +kernel)
private theorem signRange31872 : Checked (pieceOK sweep) 31872 31904 :=
  checked_range _ 31872 32 (by decide +kernel)
private theorem signRange31904 : Checked (pieceOK sweep) 31904 31936 :=
  checked_range _ 31904 32 (by decide +kernel)
private theorem signRange31936 : Checked (pieceOK sweep) 31936 31968 :=
  checked_range _ 31936 32 (by decide +kernel)
private theorem signRange31968 : Checked (pieceOK sweep) 31968 32000 :=
  checked_range _ 31968 32 (by decide +kernel)
private theorem signRange32000 : Checked (pieceOK sweep) 32000 32032 :=
  checked_range _ 32000 32 (by decide +kernel)
private theorem signRange32032 : Checked (pieceOK sweep) 32032 32064 :=
  checked_range _ 32032 32 (by decide +kernel)
private theorem signRange32064 : Checked (pieceOK sweep) 32064 32096 :=
  checked_range _ 32064 32 (by decide +kernel)
private theorem signRange32096 : Checked (pieceOK sweep) 32096 32128 :=
  checked_range _ 32096 32 (by decide +kernel)
private theorem signRange32128 : Checked (pieceOK sweep) 32128 32160 :=
  checked_range _ 32128 32 (by decide +kernel)
private theorem signRange32160 : Checked (pieceOK sweep) 32160 32192 :=
  checked_range _ 32160 32 (by decide +kernel)
private theorem signRange32192 : Checked (pieceOK sweep) 32192 32224 :=
  checked_range _ 32192 32 (by decide +kernel)
private theorem signRange32224 : Checked (pieceOK sweep) 32224 32256 :=
  checked_range _ 32224 32 (by decide +kernel)
private theorem signRange32256 : Checked (pieceOK sweep) 32256 32288 :=
  checked_range _ 32256 32 (by decide +kernel)
private theorem signRange32288 : Checked (pieceOK sweep) 32288 32320 :=
  checked_range _ 32288 32 (by decide +kernel)
private theorem signRange32320 : Checked (pieceOK sweep) 32320 32352 :=
  checked_range _ 32320 32 (by decide +kernel)
private theorem signRange32352 : Checked (pieceOK sweep) 32352 32384 :=
  checked_range _ 32352 32 (by decide +kernel)
private theorem signRange32384 : Checked (pieceOK sweep) 32384 32416 :=
  checked_range _ 32384 32 (by decide +kernel)
private theorem signRange32416 : Checked (pieceOK sweep) 32416 32448 :=
  checked_range _ 32416 32 (by decide +kernel)
private theorem signRange32448 : Checked (pieceOK sweep) 32448 32480 :=
  checked_range _ 32448 32 (by decide +kernel)
private theorem signRange32480 : Checked (pieceOK sweep) 32480 32512 :=
  checked_range _ 32480 32 (by decide +kernel)
private theorem signRange32512 : Checked (pieceOK sweep) 32512 32544 :=
  checked_range _ 32512 32 (by decide +kernel)
private theorem signRange32544 : Checked (pieceOK sweep) 32544 32576 :=
  checked_range _ 32544 32 (by decide +kernel)
private theorem signRange32576 : Checked (pieceOK sweep) 32576 32608 :=
  checked_range _ 32576 32 (by decide +kernel)
private theorem signRange32608 : Checked (pieceOK sweep) 32608 32640 :=
  checked_range _ 32608 32 (by decide +kernel)
private theorem signRange32640 : Checked (pieceOK sweep) 32640 32672 :=
  checked_range _ 32640 32 (by decide +kernel)
private theorem signRange32672 : Checked (pieceOK sweep) 32672 32704 :=
  checked_range _ 32672 32 (by decide +kernel)
private theorem signRange32704 : Checked (pieceOK sweep) 32704 32736 :=
  checked_range _ 32704 32 (by decide +kernel)
private theorem signRange32736 : Checked (pieceOK sweep) 32736 32768 :=
  checked_range _ 32736 32 (by decide +kernel)
theorem signBlock31 : Checked (pieceOK sweep) 31744 32768 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange31744 signRange31776) (Sweep.Checked.join signRange31808 signRange31840)) (Sweep.Checked.join (Sweep.Checked.join signRange31872 signRange31904) (Sweep.Checked.join signRange31936 signRange31968))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange32000 signRange32032) (Sweep.Checked.join signRange32064 signRange32096)) (Sweep.Checked.join (Sweep.Checked.join signRange32128 signRange32160) (Sweep.Checked.join signRange32192 signRange32224)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange32256 signRange32288) (Sweep.Checked.join signRange32320 signRange32352)) (Sweep.Checked.join (Sweep.Checked.join signRange32384 signRange32416) (Sweep.Checked.join signRange32448 signRange32480))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange32512 signRange32544) (Sweep.Checked.join signRange32576 signRange32608)) (Sweep.Checked.join (Sweep.Checked.join signRange32640 signRange32672) (Sweep.Checked.join signRange32704 signRange32736)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
