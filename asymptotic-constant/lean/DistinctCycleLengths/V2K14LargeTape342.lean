module
public import DistinctCycleLengths.V2K14LargeTape342Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape342
open RawBasis

theorem valid : data342.tapeOK bits :=
  tape_of_score data342 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape342
