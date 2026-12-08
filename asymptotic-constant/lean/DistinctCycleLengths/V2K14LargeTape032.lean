module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape032
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xcf533cfccf77bd7dc777bdbddf7fffff4ffff9f99f7f7777cfcff0fddfdf707fc2bded1dd5aadfaf8ffff5f55babfbfbc7b7bdbddfafffffdfdff0fffbfbf1fe
theorem valid : data32.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape032
