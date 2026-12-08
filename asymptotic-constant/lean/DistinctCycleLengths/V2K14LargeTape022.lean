module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape022
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xffefeaefef55efff00d555d5d555d5dff7f7a7f7f755f7f7005b515b5b515bfb1f151515150a151f002f2a2f2f2a2f7ff757555757a257f701fbabfbfbabfbfe
theorem valid : data22.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape022
