module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape052
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3323013333efc533ffefc5ffffa301ffccbf35ccffbf35ffccbf35ccffbf35ff2033333520ffff352033333520ffff3580ccccc480ccccc580ffffc5a3fffff6
theorem valid : data52.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape052
