module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape054
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x87ff0dfff000f01188ffddffffbbff117000d000f000f01188ffddffffbbff1188ffddffffbbff11770fdd0f0000000188ffddffffbbff11770fdd0fff0bff1e
theorem valid : data54.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape054
