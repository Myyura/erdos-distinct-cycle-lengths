module
public import DistinctCycleLengths.V2K14LargeTape384Part21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape384
open RawBasis

theorem valid : data384.tapeOK bits :=
  tape_of_score data384 bits cap b0_0 cols (by decide +kernel) cols_eq
    check_b0_0 (by decide +kernel)

end DistinctCycleLengths.V2K14Moving.LargeSpectra.Tape384
