module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape007
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0x7edd7ff763fb7bdf5daf7cbd7dbffdfffe9d7f57d96edf67addff977ddeffd7ffad5a1ba7f77afffb5fbaddff875b5fbffdfabbfdf67ff7fb5fbfdfffd7fbffe
theorem valid : data7.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape007
