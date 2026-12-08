module
public import DistinctCycleLengths.V2K14LargeTape385Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape385
open RawBasis

theorem valid : data385.tapeOK bits :=
  tape_of_score data385 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape385
