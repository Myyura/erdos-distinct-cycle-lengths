module
public import DistinctCycleLengths.V2K14LargeTape349Part06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape349
open RawBasis

theorem valid : data349.tapeOK bits :=
  tape_of_score data349 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape349
