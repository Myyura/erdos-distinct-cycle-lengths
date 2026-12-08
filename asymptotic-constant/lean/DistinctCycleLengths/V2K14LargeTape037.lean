module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape037
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xbe777e67fe57ff7fd9ddc99dd95dcddfd3fdf7ff75abf7bff7ffc77f662646677faba7bafe13bf3bffbf8ffbd95dcddff5bbb59b75abf7bff7ffc77ff7bfdffe
theorem valid : data37.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape037
