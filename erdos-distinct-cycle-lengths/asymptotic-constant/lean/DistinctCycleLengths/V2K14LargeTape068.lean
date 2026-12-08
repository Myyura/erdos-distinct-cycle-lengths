module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape068
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfd00ff01f00f4ff1000000010d0ff0f1f14f7ffdf14f7ffdf14f7ffdf14f7ffdf14f7ffdf14f7ffdf14f7ffdf14f7ffd0d00f000fd00ff010d0ff0f1fd7ffffe
theorem valid : data68.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape068
