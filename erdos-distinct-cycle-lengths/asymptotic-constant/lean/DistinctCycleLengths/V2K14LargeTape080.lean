module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape080
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e
theorem valid : data80.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape080
