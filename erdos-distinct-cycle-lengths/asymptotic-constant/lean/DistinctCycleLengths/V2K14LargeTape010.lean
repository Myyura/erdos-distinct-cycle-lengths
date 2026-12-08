module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape010
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x167ddfdf76afffbf76fbd6df7fdbdffffffd0f4f3babb0b9fdfb4fdfabbbb9bf6ff99791d92ff767ff969797dff6f7f7ffff0797dfbff1f7fff697f7bffff7fe
theorem valid : data10.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape010
