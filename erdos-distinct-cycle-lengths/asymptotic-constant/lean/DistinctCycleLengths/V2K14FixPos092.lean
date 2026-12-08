module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange94208 : Checked (pieceOK sweep) 94208 94240 :=
  checked_range _ 94208 32 (by decide +kernel)
private theorem signRange94240 : Checked (pieceOK sweep) 94240 94272 :=
  checked_range _ 94240 32 (by decide +kernel)
private theorem signRange94272 : Checked (pieceOK sweep) 94272 94304 :=
  checked_range _ 94272 32 (by decide +kernel)
private theorem signRange94304 : Checked (pieceOK sweep) 94304 94336 :=
  checked_range _ 94304 32 (by decide +kernel)
private theorem signRange94336 : Checked (pieceOK sweep) 94336 94368 :=
  checked_range _ 94336 32 (by decide +kernel)
private theorem signRange94368 : Checked (pieceOK sweep) 94368 94400 :=
  checked_range _ 94368 32 (by decide +kernel)
private theorem signRange94400 : Checked (pieceOK sweep) 94400 94432 :=
  checked_range _ 94400 32 (by decide +kernel)
private theorem signRange94432 : Checked (pieceOK sweep) 94432 94464 :=
  checked_range _ 94432 32 (by decide +kernel)
private theorem signRange94464 : Checked (pieceOK sweep) 94464 94496 :=
  checked_range _ 94464 32 (by decide +kernel)
private theorem signRange94496 : Checked (pieceOK sweep) 94496 94528 :=
  checked_range _ 94496 32 (by decide +kernel)
private theorem signRange94528 : Checked (pieceOK sweep) 94528 94560 :=
  checked_range _ 94528 32 (by decide +kernel)
private theorem signRange94560 : Checked (pieceOK sweep) 94560 94592 :=
  checked_range _ 94560 32 (by decide +kernel)
private theorem signRange94592 : Checked (pieceOK sweep) 94592 94624 :=
  checked_range _ 94592 32 (by decide +kernel)
private theorem signRange94624 : Checked (pieceOK sweep) 94624 94656 :=
  checked_range _ 94624 32 (by decide +kernel)
private theorem signRange94656 : Checked (pieceOK sweep) 94656 94688 :=
  checked_range _ 94656 32 (by decide +kernel)
private theorem signRange94688 : Checked (pieceOK sweep) 94688 94720 :=
  checked_range _ 94688 32 (by decide +kernel)
private theorem signRange94720 : Checked (pieceOK sweep) 94720 94752 :=
  checked_range _ 94720 32 (by decide +kernel)
private theorem signRange94752 : Checked (pieceOK sweep) 94752 94784 :=
  checked_range _ 94752 32 (by decide +kernel)
private theorem signRange94784 : Checked (pieceOK sweep) 94784 94816 :=
  checked_range _ 94784 32 (by decide +kernel)
private theorem signRange94816 : Checked (pieceOK sweep) 94816 94848 :=
  checked_range _ 94816 32 (by decide +kernel)
private theorem signRange94848 : Checked (pieceOK sweep) 94848 94880 :=
  checked_range _ 94848 32 (by decide +kernel)
private theorem signRange94880 : Checked (pieceOK sweep) 94880 94912 :=
  checked_range _ 94880 32 (by decide +kernel)
private theorem signRange94912 : Checked (pieceOK sweep) 94912 94944 :=
  checked_range _ 94912 32 (by decide +kernel)
private theorem signRange94944 : Checked (pieceOK sweep) 94944 94976 :=
  checked_range _ 94944 32 (by decide +kernel)
private theorem signRange94976 : Checked (pieceOK sweep) 94976 95008 :=
  checked_range _ 94976 32 (by decide +kernel)
private theorem signRange95008 : Checked (pieceOK sweep) 95008 95040 :=
  checked_range _ 95008 32 (by decide +kernel)
private theorem signRange95040 : Checked (pieceOK sweep) 95040 95072 :=
  checked_range _ 95040 32 (by decide +kernel)
private theorem signRange95072 : Checked (pieceOK sweep) 95072 95104 :=
  checked_range _ 95072 32 (by decide +kernel)
private theorem signRange95104 : Checked (pieceOK sweep) 95104 95136 :=
  checked_range _ 95104 32 (by decide +kernel)
private theorem signRange95136 : Checked (pieceOK sweep) 95136 95168 :=
  checked_range _ 95136 32 (by decide +kernel)
private theorem signRange95168 : Checked (pieceOK sweep) 95168 95200 :=
  checked_range _ 95168 32 (by decide +kernel)
private theorem signRange95200 : Checked (pieceOK sweep) 95200 95232 :=
  checked_range _ 95200 32 (by decide +kernel)
theorem signBlock92 : Checked (pieceOK sweep) 94208 95232 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange94208 signRange94240) (Sweep.Checked.join signRange94272 signRange94304)) (Sweep.Checked.join (Sweep.Checked.join signRange94336 signRange94368) (Sweep.Checked.join signRange94400 signRange94432))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange94464 signRange94496) (Sweep.Checked.join signRange94528 signRange94560)) (Sweep.Checked.join (Sweep.Checked.join signRange94592 signRange94624) (Sweep.Checked.join signRange94656 signRange94688)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange94720 signRange94752) (Sweep.Checked.join signRange94784 signRange94816)) (Sweep.Checked.join (Sweep.Checked.join signRange94848 signRange94880) (Sweep.Checked.join signRange94912 signRange94944))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange94976 signRange95008) (Sweep.Checked.join signRange95040 signRange95072)) (Sweep.Checked.join (Sweep.Checked.join signRange95104 signRange95136) (Sweep.Checked.join signRange95168 signRange95200)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
