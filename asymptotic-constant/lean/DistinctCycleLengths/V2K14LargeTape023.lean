module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape023
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfffbeafbfb55fbff00d555d5d555d5f7dfdf9bdfdf55dfdf00674567674567ef3715151515221537003b2a3b3b2a3b7fdf575557578a57df01efabefefabeffe
theorem valid : data23.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape023
