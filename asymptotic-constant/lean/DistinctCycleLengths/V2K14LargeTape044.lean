module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape044
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xbb27ddaeb177d7ee5faa5faaffafffaf5faa5faaffafffaf2201bb272011b177000011220001112755af55af5fff5fff55af55af5fff5fff112257bb112777be
theorem valid : data44.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape044
