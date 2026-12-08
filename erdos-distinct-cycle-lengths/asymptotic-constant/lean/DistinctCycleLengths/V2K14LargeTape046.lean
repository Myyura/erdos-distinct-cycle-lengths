module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape046
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x5a855a850000ffdfaddfaddfaddfaddfbf5bbf5bbf5bbf5b0000a55b000100015a85ad5affdfffdfaddfaddfaddfaddfbf5bbf5bbf5bbf5ba55ba55b0001bffe
theorem valid : data46.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape046
