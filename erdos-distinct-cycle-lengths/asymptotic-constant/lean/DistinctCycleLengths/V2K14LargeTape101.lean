module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis25

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape101
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x100010117ffffffffffffffffffffffffffffffff0000000100010117000101170117177effffffffffffffffffffffffffffffff000101170117177e
theorem valid : data101.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape101
