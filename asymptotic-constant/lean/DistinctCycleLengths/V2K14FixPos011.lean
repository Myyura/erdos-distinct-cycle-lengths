module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange11264 : Checked (pieceOK sweep) 11264 11296 :=
  checked_range _ 11264 32 (by decide +kernel)
private theorem signRange11296 : Checked (pieceOK sweep) 11296 11328 :=
  checked_range _ 11296 32 (by decide +kernel)
private theorem signRange11328 : Checked (pieceOK sweep) 11328 11360 :=
  checked_range _ 11328 32 (by decide +kernel)
private theorem signRange11360 : Checked (pieceOK sweep) 11360 11392 :=
  checked_range _ 11360 32 (by decide +kernel)
private theorem signRange11392 : Checked (pieceOK sweep) 11392 11424 :=
  checked_range _ 11392 32 (by decide +kernel)
private theorem signRange11424 : Checked (pieceOK sweep) 11424 11456 :=
  checked_range _ 11424 32 (by decide +kernel)
private theorem signRange11456 : Checked (pieceOK sweep) 11456 11488 :=
  checked_range _ 11456 32 (by decide +kernel)
private theorem signRange11488 : Checked (pieceOK sweep) 11488 11520 :=
  checked_range _ 11488 32 (by decide +kernel)
private theorem signRange11520 : Checked (pieceOK sweep) 11520 11552 :=
  checked_range _ 11520 32 (by decide +kernel)
private theorem signRange11552 : Checked (pieceOK sweep) 11552 11584 :=
  checked_range _ 11552 32 (by decide +kernel)
private theorem signRange11584 : Checked (pieceOK sweep) 11584 11616 :=
  checked_range _ 11584 32 (by decide +kernel)
private theorem signRange11616 : Checked (pieceOK sweep) 11616 11648 :=
  checked_range _ 11616 32 (by decide +kernel)
private theorem signRange11648 : Checked (pieceOK sweep) 11648 11680 :=
  checked_range _ 11648 32 (by decide +kernel)
private theorem signRange11680 : Checked (pieceOK sweep) 11680 11712 :=
  checked_range _ 11680 32 (by decide +kernel)
private theorem signRange11712 : Checked (pieceOK sweep) 11712 11744 :=
  checked_range _ 11712 32 (by decide +kernel)
private theorem signRange11744 : Checked (pieceOK sweep) 11744 11776 :=
  checked_range _ 11744 32 (by decide +kernel)
private theorem signRange11776 : Checked (pieceOK sweep) 11776 11808 :=
  checked_range _ 11776 32 (by decide +kernel)
private theorem signRange11808 : Checked (pieceOK sweep) 11808 11840 :=
  checked_range _ 11808 32 (by decide +kernel)
private theorem signRange11840 : Checked (pieceOK sweep) 11840 11872 :=
  checked_range _ 11840 32 (by decide +kernel)
private theorem signRange11872 : Checked (pieceOK sweep) 11872 11904 :=
  checked_range _ 11872 32 (by decide +kernel)
private theorem signRange11904 : Checked (pieceOK sweep) 11904 11936 :=
  checked_range _ 11904 32 (by decide +kernel)
private theorem signRange11936 : Checked (pieceOK sweep) 11936 11968 :=
  checked_range _ 11936 32 (by decide +kernel)
private theorem signRange11968 : Checked (pieceOK sweep) 11968 12000 :=
  checked_range _ 11968 32 (by decide +kernel)
private theorem signRange12000 : Checked (pieceOK sweep) 12000 12032 :=
  checked_range _ 12000 32 (by decide +kernel)
private theorem signRange12032 : Checked (pieceOK sweep) 12032 12064 :=
  checked_range _ 12032 32 (by decide +kernel)
private theorem signRange12064 : Checked (pieceOK sweep) 12064 12096 :=
  checked_range _ 12064 32 (by decide +kernel)
private theorem signRange12096 : Checked (pieceOK sweep) 12096 12128 :=
  checked_range _ 12096 32 (by decide +kernel)
private theorem signRange12128 : Checked (pieceOK sweep) 12128 12160 :=
  checked_range _ 12128 32 (by decide +kernel)
private theorem signRange12160 : Checked (pieceOK sweep) 12160 12192 :=
  checked_range _ 12160 32 (by decide +kernel)
private theorem signRange12192 : Checked (pieceOK sweep) 12192 12224 :=
  checked_range _ 12192 32 (by decide +kernel)
private theorem signRange12224 : Checked (pieceOK sweep) 12224 12256 :=
  checked_range _ 12224 32 (by decide +kernel)
private theorem signRange12256 : Checked (pieceOK sweep) 12256 12288 :=
  checked_range _ 12256 32 (by decide +kernel)
theorem signBlock11 : Checked (pieceOK sweep) 11264 12288 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange11264 signRange11296) (Sweep.Checked.join signRange11328 signRange11360)) (Sweep.Checked.join (Sweep.Checked.join signRange11392 signRange11424) (Sweep.Checked.join signRange11456 signRange11488))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange11520 signRange11552) (Sweep.Checked.join signRange11584 signRange11616)) (Sweep.Checked.join (Sweep.Checked.join signRange11648 signRange11680) (Sweep.Checked.join signRange11712 signRange11744)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange11776 signRange11808) (Sweep.Checked.join signRange11840 signRange11872)) (Sweep.Checked.join (Sweep.Checked.join signRange11904 signRange11936) (Sweep.Checked.join signRange11968 signRange12000))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange12032 signRange12064) (Sweep.Checked.join signRange12096 signRange12128)) (Sweep.Checked.join (Sweep.Checked.join signRange12160 signRange12192) (Sweep.Checked.join signRange12224 signRange12256)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
