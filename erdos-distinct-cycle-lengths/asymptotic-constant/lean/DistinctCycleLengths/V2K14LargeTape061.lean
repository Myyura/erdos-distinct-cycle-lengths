module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape061
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x626644646626646743430c3c43833c3d63674c7c67a77c7f63674c7c67a77c7f63674c7c67a77c7f63674c7c67a77c7f2125485825a5585b737fcdfd7fbffdfe
theorem valid : data61.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape061
