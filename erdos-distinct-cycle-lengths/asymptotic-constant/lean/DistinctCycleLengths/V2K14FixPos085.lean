module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange87040 : Checked (pieceOK sweep) 87040 87072 :=
  checked_range _ 87040 32 (by decide +kernel)
private theorem signRange87072 : Checked (pieceOK sweep) 87072 87104 :=
  checked_range _ 87072 32 (by decide +kernel)
private theorem signRange87104 : Checked (pieceOK sweep) 87104 87136 :=
  checked_range _ 87104 32 (by decide +kernel)
private theorem signRange87136 : Checked (pieceOK sweep) 87136 87168 :=
  checked_range _ 87136 32 (by decide +kernel)
private theorem signRange87168 : Checked (pieceOK sweep) 87168 87200 :=
  checked_range _ 87168 32 (by decide +kernel)
private theorem signRange87200 : Checked (pieceOK sweep) 87200 87232 :=
  checked_range _ 87200 32 (by decide +kernel)
private theorem signRange87232 : Checked (pieceOK sweep) 87232 87264 :=
  checked_range _ 87232 32 (by decide +kernel)
private theorem signRange87264 : Checked (pieceOK sweep) 87264 87296 :=
  checked_range _ 87264 32 (by decide +kernel)
private theorem signRange87296 : Checked (pieceOK sweep) 87296 87328 :=
  checked_range _ 87296 32 (by decide +kernel)
private theorem signRange87328 : Checked (pieceOK sweep) 87328 87360 :=
  checked_range _ 87328 32 (by decide +kernel)
private theorem signRange87360 : Checked (pieceOK sweep) 87360 87392 :=
  checked_range _ 87360 32 (by decide +kernel)
private theorem signRange87392 : Checked (pieceOK sweep) 87392 87424 :=
  checked_range _ 87392 32 (by decide +kernel)
private theorem signRange87424 : Checked (pieceOK sweep) 87424 87456 :=
  checked_range _ 87424 32 (by decide +kernel)
private theorem signRange87456 : Checked (pieceOK sweep) 87456 87488 :=
  checked_range _ 87456 32 (by decide +kernel)
private theorem signRange87488 : Checked (pieceOK sweep) 87488 87520 :=
  checked_range _ 87488 32 (by decide +kernel)
private theorem signRange87520 : Checked (pieceOK sweep) 87520 87552 :=
  checked_range _ 87520 32 (by decide +kernel)
private theorem signRange87552 : Checked (pieceOK sweep) 87552 87584 :=
  checked_range _ 87552 32 (by decide +kernel)
private theorem signRange87584 : Checked (pieceOK sweep) 87584 87616 :=
  checked_range _ 87584 32 (by decide +kernel)
private theorem signRange87616 : Checked (pieceOK sweep) 87616 87648 :=
  checked_range _ 87616 32 (by decide +kernel)
private theorem signRange87648 : Checked (pieceOK sweep) 87648 87680 :=
  checked_range _ 87648 32 (by decide +kernel)
private theorem signRange87680 : Checked (pieceOK sweep) 87680 87712 :=
  checked_range _ 87680 32 (by decide +kernel)
private theorem signRange87712 : Checked (pieceOK sweep) 87712 87744 :=
  checked_range _ 87712 32 (by decide +kernel)
private theorem signRange87744 : Checked (pieceOK sweep) 87744 87776 :=
  checked_range _ 87744 32 (by decide +kernel)
private theorem signRange87776 : Checked (pieceOK sweep) 87776 87808 :=
  checked_range _ 87776 32 (by decide +kernel)
private theorem signRange87808 : Checked (pieceOK sweep) 87808 87840 :=
  checked_range _ 87808 32 (by decide +kernel)
private theorem signRange87840 : Checked (pieceOK sweep) 87840 87872 :=
  checked_range _ 87840 32 (by decide +kernel)
private theorem signRange87872 : Checked (pieceOK sweep) 87872 87904 :=
  checked_range _ 87872 32 (by decide +kernel)
private theorem signRange87904 : Checked (pieceOK sweep) 87904 87936 :=
  checked_range _ 87904 32 (by decide +kernel)
private theorem signRange87936 : Checked (pieceOK sweep) 87936 87968 :=
  checked_range _ 87936 32 (by decide +kernel)
private theorem signRange87968 : Checked (pieceOK sweep) 87968 88000 :=
  checked_range _ 87968 32 (by decide +kernel)
private theorem signRange88000 : Checked (pieceOK sweep) 88000 88032 :=
  checked_range _ 88000 32 (by decide +kernel)
private theorem signRange88032 : Checked (pieceOK sweep) 88032 88064 :=
  checked_range _ 88032 32 (by decide +kernel)
theorem signBlock85 : Checked (pieceOK sweep) 87040 88064 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange87040 signRange87072) (Sweep.Checked.join signRange87104 signRange87136)) (Sweep.Checked.join (Sweep.Checked.join signRange87168 signRange87200) (Sweep.Checked.join signRange87232 signRange87264))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange87296 signRange87328) (Sweep.Checked.join signRange87360 signRange87392)) (Sweep.Checked.join (Sweep.Checked.join signRange87424 signRange87456) (Sweep.Checked.join signRange87488 signRange87520)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange87552 signRange87584) (Sweep.Checked.join signRange87616 signRange87648)) (Sweep.Checked.join (Sweep.Checked.join signRange87680 signRange87712) (Sweep.Checked.join signRange87744 signRange87776))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange87808 signRange87840) (Sweep.Checked.join signRange87872 signRange87904)) (Sweep.Checked.join (Sweep.Checked.join signRange87936 signRange87968) (Sweep.Checked.join signRange88000 signRange88032)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
