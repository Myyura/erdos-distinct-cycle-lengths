module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape090
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xffffffffffffffff00000001000101170000000100010117ffffffffffffffff000101170117177fffffffffffffffffffffffffffffffff000101170117177e
theorem valid : data90.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape090
