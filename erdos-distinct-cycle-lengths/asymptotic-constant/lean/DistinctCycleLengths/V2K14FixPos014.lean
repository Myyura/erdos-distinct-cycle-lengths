module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange14336 : Checked (pieceOK sweep) 14336 14368 :=
  checked_range _ 14336 32 (by decide +kernel)
private theorem signRange14368 : Checked (pieceOK sweep) 14368 14400 :=
  checked_range _ 14368 32 (by decide +kernel)
private theorem signRange14400 : Checked (pieceOK sweep) 14400 14432 :=
  checked_range _ 14400 32 (by decide +kernel)
private theorem signRange14432 : Checked (pieceOK sweep) 14432 14464 :=
  checked_range _ 14432 32 (by decide +kernel)
private theorem signRange14464 : Checked (pieceOK sweep) 14464 14496 :=
  checked_range _ 14464 32 (by decide +kernel)
private theorem signRange14496 : Checked (pieceOK sweep) 14496 14528 :=
  checked_range _ 14496 32 (by decide +kernel)
private theorem signRange14528 : Checked (pieceOK sweep) 14528 14560 :=
  checked_range _ 14528 32 (by decide +kernel)
private theorem signRange14560 : Checked (pieceOK sweep) 14560 14592 :=
  checked_range _ 14560 32 (by decide +kernel)
private theorem signRange14592 : Checked (pieceOK sweep) 14592 14624 :=
  checked_range _ 14592 32 (by decide +kernel)
private theorem signRange14624 : Checked (pieceOK sweep) 14624 14656 :=
  checked_range _ 14624 32 (by decide +kernel)
private theorem signRange14656 : Checked (pieceOK sweep) 14656 14688 :=
  checked_range _ 14656 32 (by decide +kernel)
private theorem signRange14688 : Checked (pieceOK sweep) 14688 14720 :=
  checked_range _ 14688 32 (by decide +kernel)
private theorem signRange14720 : Checked (pieceOK sweep) 14720 14752 :=
  checked_range _ 14720 32 (by decide +kernel)
private theorem signRange14752 : Checked (pieceOK sweep) 14752 14784 :=
  checked_range _ 14752 32 (by decide +kernel)
private theorem signRange14784 : Checked (pieceOK sweep) 14784 14816 :=
  checked_range _ 14784 32 (by decide +kernel)
private theorem signRange14816 : Checked (pieceOK sweep) 14816 14848 :=
  checked_range _ 14816 32 (by decide +kernel)
private theorem signRange14848 : Checked (pieceOK sweep) 14848 14880 :=
  checked_range _ 14848 32 (by decide +kernel)
private theorem signRange14880 : Checked (pieceOK sweep) 14880 14912 :=
  checked_range _ 14880 32 (by decide +kernel)
private theorem signRange14912 : Checked (pieceOK sweep) 14912 14944 :=
  checked_range _ 14912 32 (by decide +kernel)
private theorem signRange14944 : Checked (pieceOK sweep) 14944 14976 :=
  checked_range _ 14944 32 (by decide +kernel)
private theorem signRange14976 : Checked (pieceOK sweep) 14976 15008 :=
  checked_range _ 14976 32 (by decide +kernel)
private theorem signRange15008 : Checked (pieceOK sweep) 15008 15040 :=
  checked_range _ 15008 32 (by decide +kernel)
private theorem signRange15040 : Checked (pieceOK sweep) 15040 15072 :=
  checked_range _ 15040 32 (by decide +kernel)
private theorem signRange15072 : Checked (pieceOK sweep) 15072 15104 :=
  checked_range _ 15072 32 (by decide +kernel)
private theorem signRange15104 : Checked (pieceOK sweep) 15104 15136 :=
  checked_range _ 15104 32 (by decide +kernel)
private theorem signRange15136 : Checked (pieceOK sweep) 15136 15168 :=
  checked_range _ 15136 32 (by decide +kernel)
private theorem signRange15168 : Checked (pieceOK sweep) 15168 15200 :=
  checked_range _ 15168 32 (by decide +kernel)
private theorem signRange15200 : Checked (pieceOK sweep) 15200 15232 :=
  checked_range _ 15200 32 (by decide +kernel)
private theorem signRange15232 : Checked (pieceOK sweep) 15232 15264 :=
  checked_range _ 15232 32 (by decide +kernel)
private theorem signRange15264 : Checked (pieceOK sweep) 15264 15296 :=
  checked_range _ 15264 32 (by decide +kernel)
private theorem signRange15296 : Checked (pieceOK sweep) 15296 15328 :=
  checked_range _ 15296 32 (by decide +kernel)
private theorem signRange15328 : Checked (pieceOK sweep) 15328 15360 :=
  checked_range _ 15328 32 (by decide +kernel)
theorem signBlock14 : Checked (pieceOK sweep) 14336 15360 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange14336 signRange14368) (Sweep.Checked.join signRange14400 signRange14432)) (Sweep.Checked.join (Sweep.Checked.join signRange14464 signRange14496) (Sweep.Checked.join signRange14528 signRange14560))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange14592 signRange14624) (Sweep.Checked.join signRange14656 signRange14688)) (Sweep.Checked.join (Sweep.Checked.join signRange14720 signRange14752) (Sweep.Checked.join signRange14784 signRange14816)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange14848 signRange14880) (Sweep.Checked.join signRange14912 signRange14944)) (Sweep.Checked.join (Sweep.Checked.join signRange14976 signRange15008) (Sweep.Checked.join signRange15040 signRange15072))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange15104 signRange15136) (Sweep.Checked.join signRange15168 signRange15200)) (Sweep.Checked.join (Sweep.Checked.join signRange15232 signRange15264) (Sweep.Checked.join signRange15296 signRange15328)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
