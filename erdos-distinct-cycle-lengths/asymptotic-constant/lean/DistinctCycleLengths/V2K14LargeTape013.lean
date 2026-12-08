module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape013
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5d595d5f5d5f1f7fee2be7eeefbb7fefe263e3f3ecfcf4fde76b8fef7fbff1f7ff7ab7bfb7ef73f34d696d6fdd9fdfffd77bbfdfff7ff1f7ee6fefffeffff7fe
theorem valid : data13.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape013
