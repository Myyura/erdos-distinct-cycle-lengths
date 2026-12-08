module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape071
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3f3f88aacc003f3feeaa3f3f3f3fccfffcfc00004400fcfccc00fcfcfcfc4455ffff082a0c00ffffae2affffffff0c3fffff00034501ffffcf03ffffffff4556
theorem valid : data71.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape071
