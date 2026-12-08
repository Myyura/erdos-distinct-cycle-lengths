module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape073
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x3dccfdc0cf73ff700cccccc043737370433373303dccfdc0437373703dfdfdf1cdccfdcd7f73ff7fcccccccd3373737f33337333cdccfdcd3373737fcdfdfdfe
theorem valid : data73.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape073
