module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis23

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape093
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c7d3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c7d3c7d7dff3c7d7dff7dffffbe
theorem valid : data93.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape093
