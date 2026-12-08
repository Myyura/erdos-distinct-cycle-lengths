module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape041
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfac933ff000000335f5fffff0505ffff33ff5f4c00330105ffff0505ffff5f5f5f5fffff0505ffff32fa0033001333ffffff0505ffff5f5f0033135f33ff0536
theorem valid : data41.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape041
