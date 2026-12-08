module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange98304 : Checked (pieceOK sweep) 98304 98336 :=
  checked_range _ 98304 32 (by decide +kernel)
private theorem signRange98336 : Checked (pieceOK sweep) 98336 98368 :=
  checked_range _ 98336 32 (by decide +kernel)
private theorem signRange98368 : Checked (pieceOK sweep) 98368 98400 :=
  checked_range _ 98368 32 (by decide +kernel)
private theorem signRange98400 : Checked (pieceOK sweep) 98400 98432 :=
  checked_range _ 98400 32 (by decide +kernel)
private theorem signRange98432 : Checked (pieceOK sweep) 98432 98464 :=
  checked_range _ 98432 32 (by decide +kernel)
private theorem signRange98464 : Checked (pieceOK sweep) 98464 98496 :=
  checked_range _ 98464 32 (by decide +kernel)
private theorem signRange98496 : Checked (pieceOK sweep) 98496 98528 :=
  checked_range _ 98496 32 (by decide +kernel)
private theorem signRange98528 : Checked (pieceOK sweep) 98528 98560 :=
  checked_range _ 98528 32 (by decide +kernel)
private theorem signRange98560 : Checked (pieceOK sweep) 98560 98592 :=
  checked_range _ 98560 32 (by decide +kernel)
private theorem signRange98592 : Checked (pieceOK sweep) 98592 98624 :=
  checked_range _ 98592 32 (by decide +kernel)
private theorem signRange98624 : Checked (pieceOK sweep) 98624 98656 :=
  checked_range _ 98624 32 (by decide +kernel)
private theorem signRange98656 : Checked (pieceOK sweep) 98656 98688 :=
  checked_range _ 98656 32 (by decide +kernel)
private theorem signRange98688 : Checked (pieceOK sweep) 98688 98720 :=
  checked_range _ 98688 32 (by decide +kernel)
private theorem signRange98720 : Checked (pieceOK sweep) 98720 98752 :=
  checked_range _ 98720 32 (by decide +kernel)
private theorem signRange98752 : Checked (pieceOK sweep) 98752 98784 :=
  checked_range _ 98752 32 (by decide +kernel)
private theorem signRange98784 : Checked (pieceOK sweep) 98784 98816 :=
  checked_range _ 98784 32 (by decide +kernel)
private theorem signRange98816 : Checked (pieceOK sweep) 98816 98848 :=
  checked_range _ 98816 32 (by decide +kernel)
private theorem signRange98848 : Checked (pieceOK sweep) 98848 98880 :=
  checked_range _ 98848 32 (by decide +kernel)
private theorem signRange98880 : Checked (pieceOK sweep) 98880 98912 :=
  checked_range _ 98880 32 (by decide +kernel)
private theorem signRange98912 : Checked (pieceOK sweep) 98912 98944 :=
  checked_range _ 98912 32 (by decide +kernel)
private theorem signRange98944 : Checked (pieceOK sweep) 98944 98976 :=
  checked_range _ 98944 32 (by decide +kernel)
private theorem signRange98976 : Checked (pieceOK sweep) 98976 99008 :=
  checked_range _ 98976 32 (by decide +kernel)
private theorem signRange99008 : Checked (pieceOK sweep) 99008 99040 :=
  checked_range _ 99008 32 (by decide +kernel)
private theorem signRange99040 : Checked (pieceOK sweep) 99040 99072 :=
  checked_range _ 99040 32 (by decide +kernel)
private theorem signRange99072 : Checked (pieceOK sweep) 99072 99104 :=
  checked_range _ 99072 32 (by decide +kernel)
private theorem signRange99104 : Checked (pieceOK sweep) 99104 99136 :=
  checked_range _ 99104 32 (by decide +kernel)
private theorem signRange99136 : Checked (pieceOK sweep) 99136 99168 :=
  checked_range _ 99136 32 (by decide +kernel)
private theorem signRange99168 : Checked (pieceOK sweep) 99168 99200 :=
  checked_range _ 99168 32 (by decide +kernel)
private theorem signRange99200 : Checked (pieceOK sweep) 99200 99232 :=
  checked_range _ 99200 32 (by decide +kernel)
private theorem signRange99232 : Checked (pieceOK sweep) 99232 99264 :=
  checked_range _ 99232 32 (by decide +kernel)
private theorem signRange99264 : Checked (pieceOK sweep) 99264 99296 :=
  checked_range _ 99264 32 (by decide +kernel)
private theorem signRange99296 : Checked (pieceOK sweep) 99296 99328 :=
  checked_range _ 99296 32 (by decide +kernel)
theorem signBlock96 : Checked (pieceOK sweep) 98304 99328 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange98304 signRange98336) (Sweep.Checked.join signRange98368 signRange98400)) (Sweep.Checked.join (Sweep.Checked.join signRange98432 signRange98464) (Sweep.Checked.join signRange98496 signRange98528))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange98560 signRange98592) (Sweep.Checked.join signRange98624 signRange98656)) (Sweep.Checked.join (Sweep.Checked.join signRange98688 signRange98720) (Sweep.Checked.join signRange98752 signRange98784)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange98816 signRange98848) (Sweep.Checked.join signRange98880 signRange98912)) (Sweep.Checked.join (Sweep.Checked.join signRange98944 signRange98976) (Sweep.Checked.join signRange99008 signRange99040))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange99072 signRange99104) (Sweep.Checked.join signRange99136 signRange99168)) (Sweep.Checked.join (Sweep.Checked.join signRange99200 signRange99232) (Sweep.Checked.join signRange99264 signRange99296)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
