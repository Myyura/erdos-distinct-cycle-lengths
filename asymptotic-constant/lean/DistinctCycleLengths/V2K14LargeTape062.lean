module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape062
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfdbf7fab57aa55aa57aa7fab57aa7fab57bf0001021555ab57bf55ab57bf55aba8157faba8157faba8152a01fdbf7fab57bf55ab57bf55ab55aa55ab57bf7ffe
theorem valid : data62.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape062
