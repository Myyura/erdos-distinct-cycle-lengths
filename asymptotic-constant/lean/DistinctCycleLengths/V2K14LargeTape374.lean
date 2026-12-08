module
public import DistinctCycleLengths.V2K14LargeTape374Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape374
open RawBasis

theorem valid : data374.tapeOK bits :=
  tape_of_score data374 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape374
