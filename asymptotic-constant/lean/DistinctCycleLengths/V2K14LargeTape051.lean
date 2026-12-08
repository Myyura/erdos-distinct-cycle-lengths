module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape051
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xff0080ff00ffff00ff0080ff80ffff8bff0080ff80ffff8bff8bfbff80ffff8bff0000ff00ffff01ff01d1ff00ffff01ff01d1ff00ffff01ff01d1ffd1ffffde
theorem valid : data51.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape051
