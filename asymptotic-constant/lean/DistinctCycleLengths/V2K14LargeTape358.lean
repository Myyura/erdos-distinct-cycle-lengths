module
public import DistinctCycleLengths.V2K14LargeTape358Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape358
open RawBasis

theorem valid : data358.tapeOK bits :=
  tape_of_score data358 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape358
