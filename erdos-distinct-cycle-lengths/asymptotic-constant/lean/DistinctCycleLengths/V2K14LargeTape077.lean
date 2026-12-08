module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape077
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x10700f1f0f1f1f7f0f0f0f1f0f1f1f7f70e01f7f1f7f7fef0f1f1f7f1f7f7feff0f0f0f1f0f10000f0f0f0f1f0f1f1f7f0f1f1f7f1f70001f0f1f1f7f1f7f7fe
theorem valid : data77.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape077
