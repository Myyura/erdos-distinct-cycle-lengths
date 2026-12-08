module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape031
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x4f5996f36fddb7f73fddb7dd7fdfffdf6ff667f66db7e7b76f826fd77faa7fff68bdb7172f7ff0f575afffaf5bfbf1fb6db7e7b77ffff5ff7faa7ffffbabfbfe
theorem valid : data31.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape031
