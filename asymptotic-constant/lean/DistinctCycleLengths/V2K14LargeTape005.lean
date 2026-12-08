module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape005
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xc5dd9dcdd95ddddf8bfa777ffdbfaffbcf7f7ef775abf7bfc97bffcdd7ffb7df4befab9bb676fe77cbfbf9fffe57bf7fcf7dbbbff6f7d7ffdbff7fdff7bffffe
theorem valid : data5.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape005
