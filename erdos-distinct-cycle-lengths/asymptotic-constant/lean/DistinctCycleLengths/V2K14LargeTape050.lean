module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape050
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7778ddd00fff0fffbbbb1111ffffffff000f000f00000111ffffffff8888ddddbbbb1111ffffffff07770ddd000f000fffffffff8888dddd0fff0fff000b111e
theorem valid : data50.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape050
