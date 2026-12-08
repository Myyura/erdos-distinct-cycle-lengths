module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape042
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfac933ff5f5fffff33ff5f4cffff05055f5fffff32fa0033ffff05050033135f000000330505ffff00330105ffff5f5f0505ffff001333ffffff5f5f33ff0536
theorem valid : data42.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape042
