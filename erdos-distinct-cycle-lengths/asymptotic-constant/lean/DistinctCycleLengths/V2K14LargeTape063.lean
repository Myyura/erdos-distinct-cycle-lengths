module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape063
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xb0f050b5baf855b5baf855bfbffd5fb5baf855bfbffd5fbfbffd5fbabdf55aba0d0d0f0a0d0d0f1a0d0d0f1aad5d5fba0d0d0f1aad5d5fbaad5d5fbabdfdffe
theorem valid : data63.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape063
