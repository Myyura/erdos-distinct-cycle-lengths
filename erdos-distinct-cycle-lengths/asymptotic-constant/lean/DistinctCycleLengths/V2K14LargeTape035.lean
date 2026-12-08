module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape035
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7e5be1f5ddafd37ffe57f5f7dfbfdfbf7c4b73fbc37dc37dfe5ffe5f07f0d7ff6e5993eededfd16fb61fbbef9ff79ff7fe5ff3efd7ffd7ffbf7fbf7f0ff1fffe
theorem valid : data35.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape035
