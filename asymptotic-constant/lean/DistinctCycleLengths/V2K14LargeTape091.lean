module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape091
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xffff0000ffff0001ffff0001ffff01170000ffff0001ffff0001ffff0117ffff0001ffff0117ffff0117ffff177fffffffff0001ffff0117ffff0117ffff177e
theorem valid : data91.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape091
