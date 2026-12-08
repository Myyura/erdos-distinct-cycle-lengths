module
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14LargeBasis06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape025
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def bits : Nat := 0xfbbbffafb5bff5ff075705557577555fffaf7777f5ff757705550b1b555fb1bb4444f55540445a5f08880faf888dfafff55577575a5f72770faf1bbbfaffbbbe
theorem valid : data25.tapeOK bits := by decide +kernel

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape025
