module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape036
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x6ed9977777cdbfcf6dddb7b77fdfffff6af7e757758a7f8f2ffff5f55babfbfb4efe737337c7cdcd6f6ff0f77f7fd0df6ffff7f77f8fdfdf7f7ff0fffbfbf1fe
theorem valid : data36.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape036
