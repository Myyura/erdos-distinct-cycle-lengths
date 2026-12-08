module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape069
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xbf002abfaa6e6ebf5400a85488ececdc7f00aa7faaaeaeff5701ab578aefefdf6ebf9d6e2abfbf7fecdc54eca85454fdaeff5daeaa7f7fbfefdf55efab5757fe
theorem valid : data69.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape069
