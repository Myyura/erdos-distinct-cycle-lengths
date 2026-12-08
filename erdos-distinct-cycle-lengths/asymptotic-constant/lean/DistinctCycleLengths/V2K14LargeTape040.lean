module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape040
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfca93f3f0055ffff03030015ffff0055153ffcfc55ffffff3f3f54fcffff55ff55ffffff01033f3fffff55ff0303153fffaa00003f2a0303ffff00553f3f0356
theorem valid : data40.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape040
