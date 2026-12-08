module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape067
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x12330001333778fcd2f3fcfdf3f76aee9abbeeefbbbf12125a7b12337bff5a7b68ec7bffecec9abb6aeebbbfeeefd2f378fcf3f7fcfd12337bff3337fffe
theorem valid : data67.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape067
