module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape045
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x1233000133376aee9abbeeefbbbf78fcd2f3fcfdf3f712125a7b12337bff5a7b68ec7bffececd2f378fcf3f7fcfd9abb6aeebbbfeeef12337bff3337fffe
theorem valid : data45.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape045
