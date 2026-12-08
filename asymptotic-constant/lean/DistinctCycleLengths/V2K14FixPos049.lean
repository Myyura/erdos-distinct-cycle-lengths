module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange50176 : Checked (pieceOK sweep) 50176 50208 :=
  checked_range _ 50176 32 (by decide +kernel)
private theorem signRange50208 : Checked (pieceOK sweep) 50208 50240 :=
  checked_range _ 50208 32 (by decide +kernel)
private theorem signRange50240 : Checked (pieceOK sweep) 50240 50272 :=
  checked_range _ 50240 32 (by decide +kernel)
private theorem signRange50272 : Checked (pieceOK sweep) 50272 50304 :=
  checked_range _ 50272 32 (by decide +kernel)
private theorem signRange50304 : Checked (pieceOK sweep) 50304 50336 :=
  checked_range _ 50304 32 (by decide +kernel)
private theorem signRange50336 : Checked (pieceOK sweep) 50336 50368 :=
  checked_range _ 50336 32 (by decide +kernel)
private theorem signRange50368 : Checked (pieceOK sweep) 50368 50400 :=
  checked_range _ 50368 32 (by decide +kernel)
private theorem signRange50400 : Checked (pieceOK sweep) 50400 50432 :=
  checked_range _ 50400 32 (by decide +kernel)
private theorem signRange50432 : Checked (pieceOK sweep) 50432 50464 :=
  checked_range _ 50432 32 (by decide +kernel)
private theorem signRange50464 : Checked (pieceOK sweep) 50464 50496 :=
  checked_range _ 50464 32 (by decide +kernel)
private theorem signRange50496 : Checked (pieceOK sweep) 50496 50528 :=
  checked_range _ 50496 32 (by decide +kernel)
private theorem signRange50528 : Checked (pieceOK sweep) 50528 50560 :=
  checked_range _ 50528 32 (by decide +kernel)
private theorem signRange50560 : Checked (pieceOK sweep) 50560 50592 :=
  checked_range _ 50560 32 (by decide +kernel)
private theorem signRange50592 : Checked (pieceOK sweep) 50592 50624 :=
  checked_range _ 50592 32 (by decide +kernel)
private theorem signRange50624 : Checked (pieceOK sweep) 50624 50656 :=
  checked_range _ 50624 32 (by decide +kernel)
private theorem signRange50656 : Checked (pieceOK sweep) 50656 50688 :=
  checked_range _ 50656 32 (by decide +kernel)
private theorem signRange50688 : Checked (pieceOK sweep) 50688 50720 :=
  checked_range _ 50688 32 (by decide +kernel)
private theorem signRange50720 : Checked (pieceOK sweep) 50720 50752 :=
  checked_range _ 50720 32 (by decide +kernel)
private theorem signRange50752 : Checked (pieceOK sweep) 50752 50784 :=
  checked_range _ 50752 32 (by decide +kernel)
private theorem signRange50784 : Checked (pieceOK sweep) 50784 50816 :=
  checked_range _ 50784 32 (by decide +kernel)
private theorem signRange50816 : Checked (pieceOK sweep) 50816 50848 :=
  checked_range _ 50816 32 (by decide +kernel)
private theorem signRange50848 : Checked (pieceOK sweep) 50848 50880 :=
  checked_range _ 50848 32 (by decide +kernel)
private theorem signRange50880 : Checked (pieceOK sweep) 50880 50912 :=
  checked_range _ 50880 32 (by decide +kernel)
private theorem signRange50912 : Checked (pieceOK sweep) 50912 50944 :=
  checked_range _ 50912 32 (by decide +kernel)
private theorem signRange50944 : Checked (pieceOK sweep) 50944 50976 :=
  checked_range _ 50944 32 (by decide +kernel)
private theorem signRange50976 : Checked (pieceOK sweep) 50976 51008 :=
  checked_range _ 50976 32 (by decide +kernel)
private theorem signRange51008 : Checked (pieceOK sweep) 51008 51040 :=
  checked_range _ 51008 32 (by decide +kernel)
private theorem signRange51040 : Checked (pieceOK sweep) 51040 51072 :=
  checked_range _ 51040 32 (by decide +kernel)
private theorem signRange51072 : Checked (pieceOK sweep) 51072 51104 :=
  checked_range _ 51072 32 (by decide +kernel)
private theorem signRange51104 : Checked (pieceOK sweep) 51104 51136 :=
  checked_range _ 51104 32 (by decide +kernel)
private theorem signRange51136 : Checked (pieceOK sweep) 51136 51168 :=
  checked_range _ 51136 32 (by decide +kernel)
private theorem signRange51168 : Checked (pieceOK sweep) 51168 51200 :=
  checked_range _ 51168 32 (by decide +kernel)
theorem signBlock49 : Checked (pieceOK sweep) 50176 51200 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange50176 signRange50208) (Sweep.Checked.join signRange50240 signRange50272)) (Sweep.Checked.join (Sweep.Checked.join signRange50304 signRange50336) (Sweep.Checked.join signRange50368 signRange50400))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange50432 signRange50464) (Sweep.Checked.join signRange50496 signRange50528)) (Sweep.Checked.join (Sweep.Checked.join signRange50560 signRange50592) (Sweep.Checked.join signRange50624 signRange50656)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange50688 signRange50720) (Sweep.Checked.join signRange50752 signRange50784)) (Sweep.Checked.join (Sweep.Checked.join signRange50816 signRange50848) (Sweep.Checked.join signRange50880 signRange50912))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange50944 signRange50976) (Sweep.Checked.join signRange51008 signRange51040)) (Sweep.Checked.join (Sweep.Checked.join signRange51072 signRange51104) (Sweep.Checked.join signRange51136 signRange51168)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
