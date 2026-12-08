module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape021
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xabffa9bba999a9bba9bb2266a9bbabff0000a6772666a677a6772666a677b7ffff3fbb3f993bbb3fbb3f6626bb3fff3f000177cf664777cf77cf664777cfffde
theorem valid : data21.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape021
