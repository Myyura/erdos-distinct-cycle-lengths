module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape076
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x2faf5050af9f50530f3ff0f33ffff3ff0f3ff0f33ffff3ff35f50000f5c5000110505050504050530f3ff0f33ffff3ff0f3ff0f33ffff3ff35f5f1f5f5c5f5f6
theorem valid : data76.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape076
