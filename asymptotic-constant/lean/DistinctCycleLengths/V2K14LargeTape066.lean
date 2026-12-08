module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape066
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x12330001333778fcd2f3fcddf3776aee9abbeecfbb3f12125a7b12337bff5a7b68ec7bffeccc9abb6aeebb3feecfd2f378fcf377fcdd12337bff3337ffde
theorem valid : data66.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape066
