module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange26624 : Checked (pieceOK sweep) 26624 26656 :=
  checked_range _ 26624 32 (by decide +kernel)
private theorem signRange26656 : Checked (pieceOK sweep) 26656 26688 :=
  checked_range _ 26656 32 (by decide +kernel)
private theorem signRange26688 : Checked (pieceOK sweep) 26688 26720 :=
  checked_range _ 26688 32 (by decide +kernel)
private theorem signRange26720 : Checked (pieceOK sweep) 26720 26752 :=
  checked_range _ 26720 32 (by decide +kernel)
private theorem signRange26752 : Checked (pieceOK sweep) 26752 26784 :=
  checked_range _ 26752 32 (by decide +kernel)
private theorem signRange26784 : Checked (pieceOK sweep) 26784 26816 :=
  checked_range _ 26784 32 (by decide +kernel)
private theorem signRange26816 : Checked (pieceOK sweep) 26816 26848 :=
  checked_range _ 26816 32 (by decide +kernel)
private theorem signRange26848 : Checked (pieceOK sweep) 26848 26880 :=
  checked_range _ 26848 32 (by decide +kernel)
private theorem signRange26880 : Checked (pieceOK sweep) 26880 26912 :=
  checked_range _ 26880 32 (by decide +kernel)
private theorem signRange26912 : Checked (pieceOK sweep) 26912 26944 :=
  checked_range _ 26912 32 (by decide +kernel)
private theorem signRange26944 : Checked (pieceOK sweep) 26944 26976 :=
  checked_range _ 26944 32 (by decide +kernel)
private theorem signRange26976 : Checked (pieceOK sweep) 26976 27008 :=
  checked_range _ 26976 32 (by decide +kernel)
private theorem signRange27008 : Checked (pieceOK sweep) 27008 27040 :=
  checked_range _ 27008 32 (by decide +kernel)
private theorem signRange27040 : Checked (pieceOK sweep) 27040 27072 :=
  checked_range _ 27040 32 (by decide +kernel)
private theorem signRange27072 : Checked (pieceOK sweep) 27072 27104 :=
  checked_range _ 27072 32 (by decide +kernel)
private theorem signRange27104 : Checked (pieceOK sweep) 27104 27136 :=
  checked_range _ 27104 32 (by decide +kernel)
private theorem signRange27136 : Checked (pieceOK sweep) 27136 27168 :=
  checked_range _ 27136 32 (by decide +kernel)
private theorem signRange27168 : Checked (pieceOK sweep) 27168 27200 :=
  checked_range _ 27168 32 (by decide +kernel)
private theorem signRange27200 : Checked (pieceOK sweep) 27200 27232 :=
  checked_range _ 27200 32 (by decide +kernel)
private theorem signRange27232 : Checked (pieceOK sweep) 27232 27264 :=
  checked_range _ 27232 32 (by decide +kernel)
private theorem signRange27264 : Checked (pieceOK sweep) 27264 27296 :=
  checked_range _ 27264 32 (by decide +kernel)
private theorem signRange27296 : Checked (pieceOK sweep) 27296 27328 :=
  checked_range _ 27296 32 (by decide +kernel)
private theorem signRange27328 : Checked (pieceOK sweep) 27328 27360 :=
  checked_range _ 27328 32 (by decide +kernel)
private theorem signRange27360 : Checked (pieceOK sweep) 27360 27392 :=
  checked_range _ 27360 32 (by decide +kernel)
private theorem signRange27392 : Checked (pieceOK sweep) 27392 27424 :=
  checked_range _ 27392 32 (by decide +kernel)
private theorem signRange27424 : Checked (pieceOK sweep) 27424 27456 :=
  checked_range _ 27424 32 (by decide +kernel)
private theorem signRange27456 : Checked (pieceOK sweep) 27456 27488 :=
  checked_range _ 27456 32 (by decide +kernel)
private theorem signRange27488 : Checked (pieceOK sweep) 27488 27520 :=
  checked_range _ 27488 32 (by decide +kernel)
private theorem signRange27520 : Checked (pieceOK sweep) 27520 27552 :=
  checked_range _ 27520 32 (by decide +kernel)
private theorem signRange27552 : Checked (pieceOK sweep) 27552 27584 :=
  checked_range _ 27552 32 (by decide +kernel)
private theorem signRange27584 : Checked (pieceOK sweep) 27584 27616 :=
  checked_range _ 27584 32 (by decide +kernel)
private theorem signRange27616 : Checked (pieceOK sweep) 27616 27648 :=
  checked_range _ 27616 32 (by decide +kernel)
theorem signBlock26 : Checked (pieceOK sweep) 26624 27648 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange26624 signRange26656) (Sweep.Checked.join signRange26688 signRange26720)) (Sweep.Checked.join (Sweep.Checked.join signRange26752 signRange26784) (Sweep.Checked.join signRange26816 signRange26848))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange26880 signRange26912) (Sweep.Checked.join signRange26944 signRange26976)) (Sweep.Checked.join (Sweep.Checked.join signRange27008 signRange27040) (Sweep.Checked.join signRange27072 signRange27104)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange27136 signRange27168) (Sweep.Checked.join signRange27200 signRange27232)) (Sweep.Checked.join (Sweep.Checked.join signRange27264 signRange27296) (Sweep.Checked.join signRange27328 signRange27360))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange27392 signRange27424) (Sweep.Checked.join signRange27456 signRange27488)) (Sweep.Checked.join (Sweep.Checked.join signRange27520 signRange27552) (Sweep.Checked.join signRange27584 signRange27616)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
