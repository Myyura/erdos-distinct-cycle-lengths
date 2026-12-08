module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape056
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x80d0f0f78dd0f0f78ddffff880dffff87ddf0f087ddffff87ddf0f087ddffff0f0f0b11ffff0b110f0f0b11ffff0b11f0f0b010f0f0b011ffffb011ffffbb1e
theorem valid : data56.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape056
