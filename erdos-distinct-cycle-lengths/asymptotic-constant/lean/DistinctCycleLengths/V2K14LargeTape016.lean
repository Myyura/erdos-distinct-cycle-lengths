module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape016
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xf1df0773fcbcdcfdfdff377ffc7fdffd8d77fbcffc73d3fdfd57cb7ffc7fdffdbda8fcfffcff1ffd7dabffbf00bfdf01bd7ff7fffcff1ffd7dabffbfffbfdffe
theorem valid : data16.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape016
