module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape011
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x37cd5bcf77fcfb7d75eddadf7fbddffffd6d9e9f7ff95777faed9ddfdffd677fdfe8c7d5aa1dbdaffba5df5babf5fffb7fedd7dfafbdbffffbf5dffbfbff7ffe
theorem valid : data11.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape011
