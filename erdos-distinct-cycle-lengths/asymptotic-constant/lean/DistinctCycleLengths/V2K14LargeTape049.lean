module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape049
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xffff0001ffff0100ff00177f00ff0101ffff0117ffff1701ffff0117ffff1701ffff0117ffff1701ffff0117ffff170000ff177fff000117ffff177fffff7e
theorem valid : data49.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape049
