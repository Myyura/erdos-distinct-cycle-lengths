module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape065
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x12129abbd2f30000123378fc6aee5a7b1233bb3ff37700013337fcddeecf7bff123378fc6aee5a7b7afe9abbd2f37bff3337fcddeecf7bfffeffbb3ff377ffde
theorem valid : data65.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape065
