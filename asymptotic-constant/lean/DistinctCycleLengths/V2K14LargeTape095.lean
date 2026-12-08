module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis23

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape095
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f1ff0f10f0ff0f00f1ff0f10f1ff0f11f7ff1f70f0ff0f00f1ff0f10f1ff0f11f7ff1f70f1ff0f11f7ff1f71f7ff1f77feff7fe
theorem valid : data95.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape095
