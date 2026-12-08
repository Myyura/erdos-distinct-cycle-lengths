module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape070
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3fccee3f3f00aa3f883f3fccaa3f3ffffc44ccfcfc0000fc00fcfc4400fcfc55ff0caeffff002aff08ffff0c2affff3fff45cfffff0103ff00ffff4503ffff56
theorem valid : data70.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape070
