module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape078
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xff01ffff00ff0001ff00ffff00ff0101ff17ffff00ff0117ff01ffff01ff1701ff17ffff00ff0117ff01ffff01ff1717ff7effff01ff177fff17ffff17ff7e
theorem valid : data78.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape078
