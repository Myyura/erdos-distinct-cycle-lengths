module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape000
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x1010001010101010001010101010101fb00fbfbfbfbfbfbfbfbfbfb00fbfbfbfbfbfb0000fbfbfbfbfbfbfbfbfbfbfb010101010101010101010101010101fe
theorem valid : data0.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape000
