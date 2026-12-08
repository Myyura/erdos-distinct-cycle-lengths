module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape020
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5557fffbbfab75f7baea3bdfbb7fbfefabbf5755ff7fabbffaf2ff517ff1fff7fefffcaf465d5e5f527afebf5e1f577f7fdfef559defdfffbafb7f57dff7bffe
theorem valid : data20.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape020
