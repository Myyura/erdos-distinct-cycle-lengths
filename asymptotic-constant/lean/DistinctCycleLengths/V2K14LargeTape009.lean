module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape009
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xb5f7dafbf5ff3f7d750bffdff71ffbff0e0f071ffdd17ff5ee7efeff7ff5bff77ff1bfffaaefcdeebfff1337ab7f5deff75ffb7feee7efffbffd57bfefff7ffe
theorem valid : data9.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape009
