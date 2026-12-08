module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape058
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe
theorem valid : data58.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape058
