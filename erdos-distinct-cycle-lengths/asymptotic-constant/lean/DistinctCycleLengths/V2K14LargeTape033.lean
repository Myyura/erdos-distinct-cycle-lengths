module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape033
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xe79d5b7fb7ddfbff66dd7b6666cfff47c7f33e3ff3ff5ddde6ff3f7777cfddcfa37f6d5d95aab7bbe6ff7f77778bffcfe7ff7d7fb7bbbffff7dd7bffffcfffde
theorem valid : data33.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape033
