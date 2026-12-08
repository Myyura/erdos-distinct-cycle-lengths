module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape017
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x95cffbfdf55f3f3f391f3f3fbff0fff56ff5ccccaaffdf6fee3fdf6f6ff5fffff5fa5ffff3f30f5f3f3f0f5ffff553f3ffffc0c5a3f3f5ffef7ff5fffffff3f6
theorem valid : data17.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape017
