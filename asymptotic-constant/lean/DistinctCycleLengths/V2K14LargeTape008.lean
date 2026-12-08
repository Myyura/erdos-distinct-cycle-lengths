module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape008
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x725a7a7bdff39ddd6f7b7fffbffbcddfbf7bcfff661b7b6ff7f0dff167f9fff75dab97afddfaf7dbd9ebb6bfdf7bbfffdfebbdbf6f7b7ffff7f9bff7f7ffdffe
theorem valid : data8.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape008
