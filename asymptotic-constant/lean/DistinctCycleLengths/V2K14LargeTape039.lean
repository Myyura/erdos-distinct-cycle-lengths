module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape039
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x112213231323333711ae13efdf23f737552657679babb3bf55aa57ab57ab7fbf44894c9d6e8ceccc55895d9d6eaeecef44ab4cbf7f8cfdcd57ab7fbf7fbffdfe
theorem valid : data39.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape039
