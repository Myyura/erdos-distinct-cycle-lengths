module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape053
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5551015555fb8b55fffb8bffffd101ffaaf747aafff747ffaaf747aafff747ff4055554740ffff474055554740ffff4780aaaa8a80aaaa8b80ffff8bd1ffffde
theorem valid : data53.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape053
