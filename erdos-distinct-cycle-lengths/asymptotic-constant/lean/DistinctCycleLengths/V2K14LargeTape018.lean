module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape018
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x52befe5e5ef6fef77acfedffffc7bfdfba2919bbbbbb999fdaff77bfbffd6fff1afff77f7ffdafbff24373f1f1d3f3f77affddefeff79ffffb1fdff7f77ffffe
theorem valid : data18.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape018
