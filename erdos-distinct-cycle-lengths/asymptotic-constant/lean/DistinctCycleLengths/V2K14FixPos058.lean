module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange59392 : Checked (pieceOK sweep) 59392 59424 :=
  checked_range _ 59392 32 (by decide +kernel)
private theorem signRange59424 : Checked (pieceOK sweep) 59424 59456 :=
  checked_range _ 59424 32 (by decide +kernel)
private theorem signRange59456 : Checked (pieceOK sweep) 59456 59488 :=
  checked_range _ 59456 32 (by decide +kernel)
private theorem signRange59488 : Checked (pieceOK sweep) 59488 59520 :=
  checked_range _ 59488 32 (by decide +kernel)
private theorem signRange59520 : Checked (pieceOK sweep) 59520 59552 :=
  checked_range _ 59520 32 (by decide +kernel)
private theorem signRange59552 : Checked (pieceOK sweep) 59552 59584 :=
  checked_range _ 59552 32 (by decide +kernel)
private theorem signRange59584 : Checked (pieceOK sweep) 59584 59616 :=
  checked_range _ 59584 32 (by decide +kernel)
private theorem signRange59616 : Checked (pieceOK sweep) 59616 59648 :=
  checked_range _ 59616 32 (by decide +kernel)
private theorem signRange59648 : Checked (pieceOK sweep) 59648 59680 :=
  checked_range _ 59648 32 (by decide +kernel)
private theorem signRange59680 : Checked (pieceOK sweep) 59680 59712 :=
  checked_range _ 59680 32 (by decide +kernel)
private theorem signRange59712 : Checked (pieceOK sweep) 59712 59744 :=
  checked_range _ 59712 32 (by decide +kernel)
private theorem signRange59744 : Checked (pieceOK sweep) 59744 59776 :=
  checked_range _ 59744 32 (by decide +kernel)
private theorem signRange59776 : Checked (pieceOK sweep) 59776 59808 :=
  checked_range _ 59776 32 (by decide +kernel)
private theorem signRange59808 : Checked (pieceOK sweep) 59808 59840 :=
  checked_range _ 59808 32 (by decide +kernel)
private theorem signRange59840 : Checked (pieceOK sweep) 59840 59872 :=
  checked_range _ 59840 32 (by decide +kernel)
private theorem signRange59872 : Checked (pieceOK sweep) 59872 59904 :=
  checked_range _ 59872 32 (by decide +kernel)
private theorem signRange59904 : Checked (pieceOK sweep) 59904 59936 :=
  checked_range _ 59904 32 (by decide +kernel)
private theorem signRange59936 : Checked (pieceOK sweep) 59936 59968 :=
  checked_range _ 59936 32 (by decide +kernel)
private theorem signRange59968 : Checked (pieceOK sweep) 59968 60000 :=
  checked_range _ 59968 32 (by decide +kernel)
private theorem signRange60000 : Checked (pieceOK sweep) 60000 60032 :=
  checked_range _ 60000 32 (by decide +kernel)
private theorem signRange60032 : Checked (pieceOK sweep) 60032 60064 :=
  checked_range _ 60032 32 (by decide +kernel)
private theorem signRange60064 : Checked (pieceOK sweep) 60064 60096 :=
  checked_range _ 60064 32 (by decide +kernel)
private theorem signRange60096 : Checked (pieceOK sweep) 60096 60128 :=
  checked_range _ 60096 32 (by decide +kernel)
private theorem signRange60128 : Checked (pieceOK sweep) 60128 60160 :=
  checked_range _ 60128 32 (by decide +kernel)
private theorem signRange60160 : Checked (pieceOK sweep) 60160 60192 :=
  checked_range _ 60160 32 (by decide +kernel)
private theorem signRange60192 : Checked (pieceOK sweep) 60192 60224 :=
  checked_range _ 60192 32 (by decide +kernel)
private theorem signRange60224 : Checked (pieceOK sweep) 60224 60256 :=
  checked_range _ 60224 32 (by decide +kernel)
private theorem signRange60256 : Checked (pieceOK sweep) 60256 60288 :=
  checked_range _ 60256 32 (by decide +kernel)
private theorem signRange60288 : Checked (pieceOK sweep) 60288 60320 :=
  checked_range _ 60288 32 (by decide +kernel)
private theorem signRange60320 : Checked (pieceOK sweep) 60320 60352 :=
  checked_range _ 60320 32 (by decide +kernel)
private theorem signRange60352 : Checked (pieceOK sweep) 60352 60384 :=
  checked_range _ 60352 32 (by decide +kernel)
private theorem signRange60384 : Checked (pieceOK sweep) 60384 60416 :=
  checked_range _ 60384 32 (by decide +kernel)
theorem signBlock58 : Checked (pieceOK sweep) 59392 60416 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange59392 signRange59424) (Sweep.Checked.join signRange59456 signRange59488)) (Sweep.Checked.join (Sweep.Checked.join signRange59520 signRange59552) (Sweep.Checked.join signRange59584 signRange59616))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange59648 signRange59680) (Sweep.Checked.join signRange59712 signRange59744)) (Sweep.Checked.join (Sweep.Checked.join signRange59776 signRange59808) (Sweep.Checked.join signRange59840 signRange59872)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange59904 signRange59936) (Sweep.Checked.join signRange59968 signRange60000)) (Sweep.Checked.join (Sweep.Checked.join signRange60032 signRange60064) (Sweep.Checked.join signRange60096 signRange60128))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange60160 signRange60192) (Sweep.Checked.join signRange60224 signRange60256)) (Sweep.Checked.join (Sweep.Checked.join signRange60288 signRange60320) (Sweep.Checked.join signRange60352 signRange60384)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
