module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange46080 : Checked (pieceOK sweep) 46080 46112 :=
  checked_range _ 46080 32 (by decide +kernel)
private theorem signRange46112 : Checked (pieceOK sweep) 46112 46144 :=
  checked_range _ 46112 32 (by decide +kernel)
private theorem signRange46144 : Checked (pieceOK sweep) 46144 46176 :=
  checked_range _ 46144 32 (by decide +kernel)
private theorem signRange46176 : Checked (pieceOK sweep) 46176 46208 :=
  checked_range _ 46176 32 (by decide +kernel)
private theorem signRange46208 : Checked (pieceOK sweep) 46208 46240 :=
  checked_range _ 46208 32 (by decide +kernel)
private theorem signRange46240 : Checked (pieceOK sweep) 46240 46272 :=
  checked_range _ 46240 32 (by decide +kernel)
private theorem signRange46272 : Checked (pieceOK sweep) 46272 46304 :=
  checked_range _ 46272 32 (by decide +kernel)
private theorem signRange46304 : Checked (pieceOK sweep) 46304 46336 :=
  checked_range _ 46304 32 (by decide +kernel)
private theorem signRange46336 : Checked (pieceOK sweep) 46336 46368 :=
  checked_range _ 46336 32 (by decide +kernel)
private theorem signRange46368 : Checked (pieceOK sweep) 46368 46400 :=
  checked_range _ 46368 32 (by decide +kernel)
private theorem signRange46400 : Checked (pieceOK sweep) 46400 46432 :=
  checked_range _ 46400 32 (by decide +kernel)
private theorem signRange46432 : Checked (pieceOK sweep) 46432 46464 :=
  checked_range _ 46432 32 (by decide +kernel)
private theorem signRange46464 : Checked (pieceOK sweep) 46464 46496 :=
  checked_range _ 46464 32 (by decide +kernel)
private theorem signRange46496 : Checked (pieceOK sweep) 46496 46528 :=
  checked_range _ 46496 32 (by decide +kernel)
private theorem signRange46528 : Checked (pieceOK sweep) 46528 46560 :=
  checked_range _ 46528 32 (by decide +kernel)
private theorem signRange46560 : Checked (pieceOK sweep) 46560 46592 :=
  checked_range _ 46560 32 (by decide +kernel)
private theorem signRange46592 : Checked (pieceOK sweep) 46592 46624 :=
  checked_range _ 46592 32 (by decide +kernel)
private theorem signRange46624 : Checked (pieceOK sweep) 46624 46656 :=
  checked_range _ 46624 32 (by decide +kernel)
private theorem signRange46656 : Checked (pieceOK sweep) 46656 46688 :=
  checked_range _ 46656 32 (by decide +kernel)
private theorem signRange46688 : Checked (pieceOK sweep) 46688 46720 :=
  checked_range _ 46688 32 (by decide +kernel)
private theorem signRange46720 : Checked (pieceOK sweep) 46720 46752 :=
  checked_range _ 46720 32 (by decide +kernel)
private theorem signRange46752 : Checked (pieceOK sweep) 46752 46784 :=
  checked_range _ 46752 32 (by decide +kernel)
private theorem signRange46784 : Checked (pieceOK sweep) 46784 46816 :=
  checked_range _ 46784 32 (by decide +kernel)
private theorem signRange46816 : Checked (pieceOK sweep) 46816 46848 :=
  checked_range _ 46816 32 (by decide +kernel)
private theorem signRange46848 : Checked (pieceOK sweep) 46848 46880 :=
  checked_range _ 46848 32 (by decide +kernel)
private theorem signRange46880 : Checked (pieceOK sweep) 46880 46912 :=
  checked_range _ 46880 32 (by decide +kernel)
private theorem signRange46912 : Checked (pieceOK sweep) 46912 46944 :=
  checked_range _ 46912 32 (by decide +kernel)
private theorem signRange46944 : Checked (pieceOK sweep) 46944 46976 :=
  checked_range _ 46944 32 (by decide +kernel)
private theorem signRange46976 : Checked (pieceOK sweep) 46976 47008 :=
  checked_range _ 46976 32 (by decide +kernel)
private theorem signRange47008 : Checked (pieceOK sweep) 47008 47040 :=
  checked_range _ 47008 32 (by decide +kernel)
private theorem signRange47040 : Checked (pieceOK sweep) 47040 47072 :=
  checked_range _ 47040 32 (by decide +kernel)
private theorem signRange47072 : Checked (pieceOK sweep) 47072 47104 :=
  checked_range _ 47072 32 (by decide +kernel)
theorem signBlock45 : Checked (pieceOK sweep) 46080 47104 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange46080 signRange46112) (Sweep.Checked.join signRange46144 signRange46176)) (Sweep.Checked.join (Sweep.Checked.join signRange46208 signRange46240) (Sweep.Checked.join signRange46272 signRange46304))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange46336 signRange46368) (Sweep.Checked.join signRange46400 signRange46432)) (Sweep.Checked.join (Sweep.Checked.join signRange46464 signRange46496) (Sweep.Checked.join signRange46528 signRange46560)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange46592 signRange46624) (Sweep.Checked.join signRange46656 signRange46688)) (Sweep.Checked.join (Sweep.Checked.join signRange46720 signRange46752) (Sweep.Checked.join signRange46784 signRange46816))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange46848 signRange46880) (Sweep.Checked.join signRange46912 signRange46944)) (Sweep.Checked.join (Sweep.Checked.join signRange46976 signRange47008) (Sweep.Checked.join signRange47040 signRange47072)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
