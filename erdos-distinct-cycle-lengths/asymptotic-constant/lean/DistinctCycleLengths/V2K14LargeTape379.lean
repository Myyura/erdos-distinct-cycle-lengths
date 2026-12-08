module
public import DistinctCycleLengths.V2K14LargeTape379Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape379
open RawBasis

theorem valid : data379.tapeOK bits :=
  tape_of_score data379 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape379
