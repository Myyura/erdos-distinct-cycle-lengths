module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape099
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e
theorem valid : data99.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape099
