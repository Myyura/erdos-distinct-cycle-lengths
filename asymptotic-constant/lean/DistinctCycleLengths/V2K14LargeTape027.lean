module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape027
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x2c3dfddfdf9f57dfb7f3dfa83df3dffdf77f003bf7ff2a3bd5f73b2a7ff73b7f3b7f7fffccddddfff7f7ff2a7ff7ff7fefcd01efefefabef67efefabcdefeffe
theorem valid : data27.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape027
