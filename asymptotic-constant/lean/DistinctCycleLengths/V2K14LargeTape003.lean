module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape003
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3ffe72f3c5d7e1f3ce9fdadfb5edf5eff7bbbaff51df75ffcfbbdbfff5fdb7ff7fdff351ebeff3f7c7fdef15defedf7ffd0bff05ef07ff1fdfbfff57fe7ffffe
theorem valid : data3.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape003
