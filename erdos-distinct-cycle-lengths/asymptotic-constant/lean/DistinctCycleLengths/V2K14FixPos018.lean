module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange18432 : Checked (pieceOK sweep) 18432 18464 :=
  checked_range _ 18432 32 (by decide +kernel)
private theorem signRange18464 : Checked (pieceOK sweep) 18464 18496 :=
  checked_range _ 18464 32 (by decide +kernel)
private theorem signRange18496 : Checked (pieceOK sweep) 18496 18528 :=
  checked_range _ 18496 32 (by decide +kernel)
private theorem signRange18528 : Checked (pieceOK sweep) 18528 18560 :=
  checked_range _ 18528 32 (by decide +kernel)
private theorem signRange18560 : Checked (pieceOK sweep) 18560 18592 :=
  checked_range _ 18560 32 (by decide +kernel)
private theorem signRange18592 : Checked (pieceOK sweep) 18592 18624 :=
  checked_range _ 18592 32 (by decide +kernel)
private theorem signRange18624 : Checked (pieceOK sweep) 18624 18656 :=
  checked_range _ 18624 32 (by decide +kernel)
private theorem signRange18656 : Checked (pieceOK sweep) 18656 18688 :=
  checked_range _ 18656 32 (by decide +kernel)
private theorem signRange18688 : Checked (pieceOK sweep) 18688 18720 :=
  checked_range _ 18688 32 (by decide +kernel)
private theorem signRange18720 : Checked (pieceOK sweep) 18720 18752 :=
  checked_range _ 18720 32 (by decide +kernel)
private theorem signRange18752 : Checked (pieceOK sweep) 18752 18784 :=
  checked_range _ 18752 32 (by decide +kernel)
private theorem signRange18784 : Checked (pieceOK sweep) 18784 18816 :=
  checked_range _ 18784 32 (by decide +kernel)
private theorem signRange18816 : Checked (pieceOK sweep) 18816 18848 :=
  checked_range _ 18816 32 (by decide +kernel)
private theorem signRange18848 : Checked (pieceOK sweep) 18848 18880 :=
  checked_range _ 18848 32 (by decide +kernel)
private theorem signRange18880 : Checked (pieceOK sweep) 18880 18912 :=
  checked_range _ 18880 32 (by decide +kernel)
private theorem signRange18912 : Checked (pieceOK sweep) 18912 18944 :=
  checked_range _ 18912 32 (by decide +kernel)
private theorem signRange18944 : Checked (pieceOK sweep) 18944 18976 :=
  checked_range _ 18944 32 (by decide +kernel)
private theorem signRange18976 : Checked (pieceOK sweep) 18976 19008 :=
  checked_range _ 18976 32 (by decide +kernel)
private theorem signRange19008 : Checked (pieceOK sweep) 19008 19040 :=
  checked_range _ 19008 32 (by decide +kernel)
private theorem signRange19040 : Checked (pieceOK sweep) 19040 19072 :=
  checked_range _ 19040 32 (by decide +kernel)
private theorem signRange19072 : Checked (pieceOK sweep) 19072 19104 :=
  checked_range _ 19072 32 (by decide +kernel)
private theorem signRange19104 : Checked (pieceOK sweep) 19104 19136 :=
  checked_range _ 19104 32 (by decide +kernel)
private theorem signRange19136 : Checked (pieceOK sweep) 19136 19168 :=
  checked_range _ 19136 32 (by decide +kernel)
private theorem signRange19168 : Checked (pieceOK sweep) 19168 19200 :=
  checked_range _ 19168 32 (by decide +kernel)
private theorem signRange19200 : Checked (pieceOK sweep) 19200 19232 :=
  checked_range _ 19200 32 (by decide +kernel)
private theorem signRange19232 : Checked (pieceOK sweep) 19232 19264 :=
  checked_range _ 19232 32 (by decide +kernel)
private theorem signRange19264 : Checked (pieceOK sweep) 19264 19296 :=
  checked_range _ 19264 32 (by decide +kernel)
private theorem signRange19296 : Checked (pieceOK sweep) 19296 19328 :=
  checked_range _ 19296 32 (by decide +kernel)
private theorem signRange19328 : Checked (pieceOK sweep) 19328 19360 :=
  checked_range _ 19328 32 (by decide +kernel)
private theorem signRange19360 : Checked (pieceOK sweep) 19360 19392 :=
  checked_range _ 19360 32 (by decide +kernel)
private theorem signRange19392 : Checked (pieceOK sweep) 19392 19424 :=
  checked_range _ 19392 32 (by decide +kernel)
private theorem signRange19424 : Checked (pieceOK sweep) 19424 19456 :=
  checked_range _ 19424 32 (by decide +kernel)
theorem signBlock18 : Checked (pieceOK sweep) 18432 19456 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange18432 signRange18464) (Sweep.Checked.join signRange18496 signRange18528)) (Sweep.Checked.join (Sweep.Checked.join signRange18560 signRange18592) (Sweep.Checked.join signRange18624 signRange18656))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange18688 signRange18720) (Sweep.Checked.join signRange18752 signRange18784)) (Sweep.Checked.join (Sweep.Checked.join signRange18816 signRange18848) (Sweep.Checked.join signRange18880 signRange18912)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange18944 signRange18976) (Sweep.Checked.join signRange19008 signRange19040)) (Sweep.Checked.join (Sweep.Checked.join signRange19072 signRange19104) (Sweep.Checked.join signRange19136 signRange19168))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange19200 signRange19232) (Sweep.Checked.join signRange19264 signRange19296)) (Sweep.Checked.join (Sweep.Checked.join signRange19328 signRange19360) (Sweep.Checked.join signRange19392 signRange19424)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
