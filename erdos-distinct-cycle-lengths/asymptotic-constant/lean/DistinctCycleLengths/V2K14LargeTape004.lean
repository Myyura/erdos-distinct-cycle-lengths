module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape004
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x49ff5fbf5ff77bfff4dc7f0dfcfdff1faeceeeef7f45ff573337ef7ffd7f7bfffedfb1f3a3bba57edf7ff3f7a7fbbdffdf7fb5fbbbbfe7ffffcdf7dfbfdffffe
theorem valid : data4.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape004
