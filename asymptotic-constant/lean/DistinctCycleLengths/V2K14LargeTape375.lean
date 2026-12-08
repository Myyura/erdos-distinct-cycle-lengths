module
public import DistinctCycleLengths.V2K14LargeTape375Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape375
open RawBasis

theorem valid : data375.tapeOK bits :=
  tape_of_score data375 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape375
