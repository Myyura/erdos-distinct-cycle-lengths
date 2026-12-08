module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape002
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x4a52a52585a55a5b4a52a52585a55a5b4a52a52585a55a5b4a52a52585a55a5b4a52a52585a55a5a4a52a52585a55a5b4a52a52585a55a5beff7f77f9ffffffe
theorem valid : data2.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape002
