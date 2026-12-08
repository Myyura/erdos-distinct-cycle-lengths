module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape024
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xf7b5a5b5f3f1e1f1b552b5f7f152f1f3005b5a5b00d352d35b5a5b7fd352d3f7ddd595d5fff7b5f7d558d5ddf75af7ff006e4a6e017f5b7f6e4a6eef7f5b7ffe
theorem valid : data24.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape024
