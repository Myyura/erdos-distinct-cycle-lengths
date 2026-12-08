module
public import DistinctCycleLengths.V2K14LargeTape356Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape356
open RawBasis

theorem valid : data356.tapeOK bits :=
  tape_of_score data356 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape356
