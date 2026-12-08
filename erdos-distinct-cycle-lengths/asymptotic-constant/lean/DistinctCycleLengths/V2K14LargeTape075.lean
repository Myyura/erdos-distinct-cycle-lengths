module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape075
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x1053033f20a3033f5f5ff0f05f5fffff534f3ffca39f3ffc5f5ff0f05f5fffff0f0ff5f5fffff5f500030030000301350f0ff5f5fffff5f5033f30f1033f35f6
theorem valid : data75.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape075
