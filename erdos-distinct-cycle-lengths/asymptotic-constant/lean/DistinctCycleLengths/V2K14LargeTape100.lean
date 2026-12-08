module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis25

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape100
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x1ffffffffffffffff0000000100010117ffffffffffffffff0001011700010117ffffffffffffffff000101170117177effffffffffffffff0117177e
theorem valid : data100.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape100
