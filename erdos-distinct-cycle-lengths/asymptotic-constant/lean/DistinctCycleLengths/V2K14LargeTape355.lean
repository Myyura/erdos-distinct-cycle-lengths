module
public import DistinctCycleLengths.V2K14LargeTape355Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape355
open RawBasis

theorem valid : data355.tapeOK bits :=
  tape_of_score data355 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape355
