module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape047
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xaa598a77aa598a7751aa558a59bb77cfaa598a77bbfbcfff59bb77cf59bb77cfaa518a55aa7b8bff51aa558b51aa558baa7b8bffaa7b8bff51aa558b7bffffde
theorem valid : data47.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape047
