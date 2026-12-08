module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape001
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xdff7e7ff00000000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff0001bf7fdff7e7fffffe
theorem valid : data1.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape001
