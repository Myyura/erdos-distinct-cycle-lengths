module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape043
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfca955ff3f3fffff55ff3f2affff03033f3fffff54fc0055ffff03030055153f000000550303ffff00550103ffff3f3f0303ffff001555ffffff3f3f55ff0356
theorem valid : data43.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape043
