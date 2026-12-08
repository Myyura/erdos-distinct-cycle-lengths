module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape082
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x99999999666666669999999d666666679999999d66666667999d9ddf6667677f9999999d66666667999d9ddf6667677f999d9ddf6667677f9ddfdfff677f7ffe
theorem valid : data82.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape082
