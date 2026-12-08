module
public import DistinctCycleLengths.V2K14LargeTape367Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape367
open RawBasis

theorem valid : data367.tapeOK bits :=
  tape_of_score data367 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape367
