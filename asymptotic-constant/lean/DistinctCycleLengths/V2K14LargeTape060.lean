module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape060
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7fdffbabd555aaaad5dfaaabd5dfaaabd500fb01805551abd555fbabd555fbab2adf51ab2adf51ab2a8a51017fdffbabd555fbabd555fbab5555aaabd5dffbfe
theorem valid : data60.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape060
