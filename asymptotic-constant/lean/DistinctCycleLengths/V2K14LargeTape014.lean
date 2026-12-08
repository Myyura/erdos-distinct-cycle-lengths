module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape014
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7cfdadb5b3ab7eff9fdfdbfff9fdfdbfbcbfff75ab9bff374f6e6b67fdefbf7ffcd7f7fa39bbc9dd65737bfd3677d7ffbdffdffbbbbfdddf67676f7f777ffffe
theorem valid : data14.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape014
