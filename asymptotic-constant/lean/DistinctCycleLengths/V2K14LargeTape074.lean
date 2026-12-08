module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape074
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x2aff5500a9ff550303ffff033fffff3f150055005400550303ffff033fffff3f03ffff033fffff3f3f550000fc55000103ffff033fffff3f3f55ff15fc55ff56
theorem valid : data74.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape074
