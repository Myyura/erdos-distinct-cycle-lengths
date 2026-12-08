module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape012
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7baaff8b7baaff8ba2118845f3bbddcf0000000151aa558b59bb77cf59bb77cff3bbddcffbbbffcf7baaff8b7baaff8b59bb77cf59bb77cf51aa558b7bffffde
theorem valid : data12.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape012
