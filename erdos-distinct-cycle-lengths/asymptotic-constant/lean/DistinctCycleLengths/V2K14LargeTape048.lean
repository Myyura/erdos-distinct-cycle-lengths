module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape048
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xaa8aaa8a59775977aa8abbcf5977fbff51555977aa8abbcf59775977bbcfbbcfaa8aaa8b51557bffaa8baa8b7bff7bff51555155aa8baa8b51557bffaa8bffde
theorem valid : data48.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape048
