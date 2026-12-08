module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape072
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5baafba0afd5ffd00aaaaaa085d5d5d08555d5505baafba085d5d5d05bfbfbf1abaafbabdfd5ffdfaaaaaaab55d5d5df5555d555abaafbab55d5d5dfabfbfbfe
theorem valid : data72.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape072
