module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape015
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xef55efffbfefffef55d500d5d555d5dff755f7f7f2f7f7f7515b005b5b515bfb150a151f1f151f152a2f002f2f2a2f7f57a257f7f757f757abfb01fbfbabfbfe
theorem valid : data15.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape015
