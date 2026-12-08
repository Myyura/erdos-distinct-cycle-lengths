module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape059
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x2c3c3c20043c3c35600f0fa0c00f0ff16c3f3fa0c43f3ff56c3f3fa0c43f3ff56c3f3fa0c43f3ff56c3f3fa0c43f3ff54c333380c43333c56fffffa3c5fffff6
theorem valid : data59.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape059
