module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape034
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5ab63dcdec5b975b5bd7bcbccf7fbc7f1afdfdfdef57ef5757bfbcbfffbfffbf58f7bff7bf4fbf4f4fffbcfffdfdfdfd5bff5bffff00ff7f7fbf7fbffd01fdfe
theorem valid : data34.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape034
