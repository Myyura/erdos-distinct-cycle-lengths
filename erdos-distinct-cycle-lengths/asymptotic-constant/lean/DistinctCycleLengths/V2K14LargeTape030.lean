module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape030
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x6e77d9cd97bf77cf6f7b5ddfb6f7f7ff2e57f78ae77f75cb697dbfabf7ff97bf4e37ef4ff3dc73cd6f7fbef773cdf7df6f7fffcbf3fdf7df7dffbfbff7dfbffe
theorem valid : data30.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape030
