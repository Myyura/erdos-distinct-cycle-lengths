module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape057
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x143c38381c1c283d85255a5a85850a5b953d7a7a9d9d2a7f953d7a7a9d9d2a7f953d7a7a9d9d2a7f953d7a7a9d9d2a7f9119626299992267d57ffbfbdfdfabfe
theorem valid : data57.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape057
