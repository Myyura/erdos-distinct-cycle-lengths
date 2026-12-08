module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape006
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3237ff7fff7f5bfbeeceeaefff45f757fcdcff0df8fdbf1f49fb5fff5fff7a7ffafff1f1abab257fdf7ff2f7a7ffbfbfdf7fb5ffbabff7f77fcdffdfffdffbfe
theorem valid : data6.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape006
