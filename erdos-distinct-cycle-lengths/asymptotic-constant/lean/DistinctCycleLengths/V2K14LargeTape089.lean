module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape089
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x93f30000060f393ff3f700010f1f3f7f060695f5595f666f060ff5f75f7f6fff595f666f61f195f55f7f6ffff1f1f5f7060f393f93f36fff0f1f3f7ff3f7fffe
theorem valid : data89.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape089
