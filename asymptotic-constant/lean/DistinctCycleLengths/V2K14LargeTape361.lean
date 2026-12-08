module
public import DistinctCycleLengths.V2K14LargeTape361Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape361
open RawBasis

theorem valid : data361.tapeOK bits :=
  tape_of_score data361 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape361
