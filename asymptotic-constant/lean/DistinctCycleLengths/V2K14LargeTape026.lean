module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape026
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xe79773f7f5b7f7ff9d5dcccdd5ddcddf7fbfcddf383c1c3d7fd7bfff7afbfb7f7aab5b7af1e9f9fbfbaf7ffbf5b7f7ff5bebb3fb7afbfb7f7fbfcddffbffdffe
theorem valid : data26.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape026
