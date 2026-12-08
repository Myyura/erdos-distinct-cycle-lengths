module
public import DistinctCycleLengths.V2K14LargeTape359Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape359
open RawBasis

theorem valid : data359.tapeOK bits :=
  tape_of_score data359 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape359
