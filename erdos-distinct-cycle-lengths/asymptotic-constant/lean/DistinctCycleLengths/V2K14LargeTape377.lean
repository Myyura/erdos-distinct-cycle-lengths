module
public import DistinctCycleLengths.V2K14LargeTape377Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape377
open RawBasis

theorem valid : data377.tapeOK bits :=
  tape_of_score data377 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape377
