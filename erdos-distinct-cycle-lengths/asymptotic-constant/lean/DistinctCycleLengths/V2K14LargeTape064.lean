module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape064
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x9abb000048cc9abbbb3f0001cccdbb3fc8c878fc78fcdafbc8ccfcddfcddfbff78fcdafb92b378fcfcddfbffb333fcdd48cc9abb9abb7bffcccdbb3fbb3fffde
theorem valid : data64.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape064
