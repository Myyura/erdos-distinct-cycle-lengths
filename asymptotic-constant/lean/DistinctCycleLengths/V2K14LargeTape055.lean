module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape055
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x70d0f0f18f0ff0f1000000017fdf00018fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf170d0000070d0f0f17fdf00017fdffbfe
theorem valid : data55.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape055
