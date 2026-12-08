module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape019
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x17fffffdf071dbfffa48b75f7b5ffa7bff1701ff7fffff17dfcc0ffdc7fddffff5effee32faf3def7fccffe73fe77fffb7ff0fbffa7bfbffff4d17ffdbffff7e
theorem valid : data19.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape019
