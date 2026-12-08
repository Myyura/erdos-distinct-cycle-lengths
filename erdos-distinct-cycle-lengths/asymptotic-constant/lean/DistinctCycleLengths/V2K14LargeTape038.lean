module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape038
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x1ff17ff71ff17ff70007e00000f7ef010ff7fff100f7ef011ff17ff71ff17ff70f07e0f1000000011ff17ff71ff17ff71ff17ff71ff17ff70f07e0f17ff7effe
theorem valid : data38.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape038
