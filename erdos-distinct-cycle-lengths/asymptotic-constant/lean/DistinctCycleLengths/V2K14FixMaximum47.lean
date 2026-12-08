module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange48128 : Checked (rawOK sweep capLookup) 48128 48160 :=
  checked_range _ 48128 32 (by decide +kernel)
private theorem maximumRange48160 : Checked (rawOK sweep capLookup) 48160 48192 :=
  checked_range _ 48160 32 (by decide +kernel)
private theorem maximumRange48192 : Checked (rawOK sweep capLookup) 48192 48224 :=
  checked_range _ 48192 32 (by decide +kernel)
private theorem maximumRange48224 : Checked (rawOK sweep capLookup) 48224 48256 :=
  checked_range _ 48224 32 (by decide +kernel)
private theorem maximumRange48256 : Checked (rawOK sweep capLookup) 48256 48288 :=
  checked_range _ 48256 32 (by decide +kernel)
private theorem maximumRange48288 : Checked (rawOK sweep capLookup) 48288 48320 :=
  checked_range _ 48288 32 (by decide +kernel)
private theorem maximumRange48320 : Checked (rawOK sweep capLookup) 48320 48352 :=
  checked_range _ 48320 32 (by decide +kernel)
private theorem maximumRange48352 : Checked (rawOK sweep capLookup) 48352 48384 :=
  checked_range _ 48352 32 (by decide +kernel)
private theorem maximumRange48384 : Checked (rawOK sweep capLookup) 48384 48416 :=
  checked_range _ 48384 32 (by decide +kernel)
private theorem maximumRange48416 : Checked (rawOK sweep capLookup) 48416 48448 :=
  checked_range _ 48416 32 (by decide +kernel)
private theorem maximumRange48448 : Checked (rawOK sweep capLookup) 48448 48480 :=
  checked_range _ 48448 32 (by decide +kernel)
private theorem maximumRange48480 : Checked (rawOK sweep capLookup) 48480 48512 :=
  checked_range _ 48480 32 (by decide +kernel)
private theorem maximumRange48512 : Checked (rawOK sweep capLookup) 48512 48544 :=
  checked_range _ 48512 32 (by decide +kernel)
private theorem maximumRange48544 : Checked (rawOK sweep capLookup) 48544 48576 :=
  checked_range _ 48544 32 (by decide +kernel)
private theorem maximumRange48576 : Checked (rawOK sweep capLookup) 48576 48608 :=
  checked_range _ 48576 32 (by decide +kernel)
private theorem maximumRange48608 : Checked (rawOK sweep capLookup) 48608 48640 :=
  checked_range _ 48608 32 (by decide +kernel)
private theorem maximumRange48640 : Checked (rawOK sweep capLookup) 48640 48672 :=
  checked_range _ 48640 32 (by decide +kernel)
private theorem maximumRange48672 : Checked (rawOK sweep capLookup) 48672 48704 :=
  checked_range _ 48672 32 (by decide +kernel)
private theorem maximumRange48704 : Checked (rawOK sweep capLookup) 48704 48736 :=
  checked_range _ 48704 32 (by decide +kernel)
private theorem maximumRange48736 : Checked (rawOK sweep capLookup) 48736 48768 :=
  checked_range _ 48736 32 (by decide +kernel)
private theorem maximumRange48768 : Checked (rawOK sweep capLookup) 48768 48800 :=
  checked_range _ 48768 32 (by decide +kernel)
private theorem maximumRange48800 : Checked (rawOK sweep capLookup) 48800 48832 :=
  checked_range _ 48800 32 (by decide +kernel)
private theorem maximumRange48832 : Checked (rawOK sweep capLookup) 48832 48864 :=
  checked_range _ 48832 32 (by decide +kernel)
private theorem maximumRange48864 : Checked (rawOK sweep capLookup) 48864 48896 :=
  checked_range _ 48864 32 (by decide +kernel)
private theorem maximumRange48896 : Checked (rawOK sweep capLookup) 48896 48928 :=
  checked_range _ 48896 32 (by decide +kernel)
private theorem maximumRange48928 : Checked (rawOK sweep capLookup) 48928 48960 :=
  checked_range _ 48928 32 (by decide +kernel)
private theorem maximumRange48960 : Checked (rawOK sweep capLookup) 48960 48992 :=
  checked_range _ 48960 32 (by decide +kernel)
private theorem maximumRange48992 : Checked (rawOK sweep capLookup) 48992 49024 :=
  checked_range _ 48992 32 (by decide +kernel)
private theorem maximumRange49024 : Checked (rawOK sweep capLookup) 49024 49051 :=
  checked_range _ 49024 27 (by decide +kernel)
theorem maximum47 : Checked (rawOK sweep capLookup) 48128 49051 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange48128 (Sweep.Checked.join maximumRange48160 maximumRange48192)) (Sweep.Checked.join (Sweep.Checked.join maximumRange48224 maximumRange48256) (Sweep.Checked.join maximumRange48288 maximumRange48320))) (Sweep.Checked.join (Sweep.Checked.join maximumRange48352 (Sweep.Checked.join maximumRange48384 maximumRange48416)) (Sweep.Checked.join (Sweep.Checked.join maximumRange48448 maximumRange48480) (Sweep.Checked.join maximumRange48512 maximumRange48544)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange48576 (Sweep.Checked.join maximumRange48608 maximumRange48640)) (Sweep.Checked.join (Sweep.Checked.join maximumRange48672 maximumRange48704) (Sweep.Checked.join maximumRange48736 maximumRange48768))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange48800 maximumRange48832) (Sweep.Checked.join maximumRange48864 maximumRange48896)) (Sweep.Checked.join (Sweep.Checked.join maximumRange48928 maximumRange48960) (Sweep.Checked.join maximumRange48992 maximumRange49024)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
