module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape029
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xe1770fff1111ff991eee96ff77eeffff69ff0777ffff1177f0007011ff667777eeee00661107ff0f77eeffffee0e660fffff1177990f7707ff667777ff0f771e
theorem valid : data29.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape029
