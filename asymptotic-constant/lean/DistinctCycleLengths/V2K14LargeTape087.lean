module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape087
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xf00ff00f0ff00ff0f00ff01f0ff00ff1f00ff01f0ff00ff1f01ff17f0ff11ff7f00ff01f0ff00ff1f01ff17f0ff11ff7f01ff17f0ff11ff7f17ff7ff1ff77ffe
theorem valid : data87.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape087
