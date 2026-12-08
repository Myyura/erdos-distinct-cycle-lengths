module
public import DistinctCycleLengths.V2K14MovingHistogram00
public import DistinctCycleLengths.V2K14MovingHistogram01
public import DistinctCycleLengths.V2K14MovingHistogram02
public import DistinctCycleLengths.V2K14MovingHistogram03
public import DistinctCycleLengths.V2K14MovingHistogram04
public import DistinctCycleLengths.V2K14MovingHistogram05
public import DistinctCycleLengths.V2K14MovingHistogram06
public import DistinctCycleLengths.V2K14MovingHistogram07
public import DistinctCycleLengths.V2K14MovingHistogram08
public import DistinctCycleLengths.V2K14MovingHistogram09
public import DistinctCycleLengths.V2K14MovingHistogram10
public import DistinctCycleLengths.V2K14MovingHistogram11
public import DistinctCycleLengths.V2K14MovingHistogram12
public import DistinctCycleLengths.V2K14MovingHistogram13
public import DistinctCycleLengths.V2K14MovingHistogram14
public import DistinctCycleLengths.V2K14MovingHistogram15
public import DistinctCycleLengths.V2K14MovingHistogram16
public import DistinctCycleLengths.V2K14MovingHistogram17
public import DistinctCycleLengths.V2K14MovingHistogram18
public import DistinctCycleLengths.V2K14MovingHistogram19
public import DistinctCycleLengths.V2K14MovingHistogram20
public import DistinctCycleLengths.V2K14MovingHistogram21
public import DistinctCycleLengths.V2K14MovingHistogram22
public import DistinctCycleLengths.V2K14MovingHistogram23
public import DistinctCycleLengths.V2K14MovingHistogram24

/-! Sorted slot histograms with native mass for all 3,150 moving laws. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

def rawLookup (sourceIndex : Nat) : PackedRow :=
  let xs := match sourceIndex / 128 with
    | 0 => block00
    | 1 => block01
    | 2 => block02
    | 3 => block03
    | 4 => block04
    | 5 => block05
    | 6 => block06
    | 7 => block07
    | 8 => block08
    | 9 => block09
    | 10 => block10
    | 11 => block11
    | 12 => block12
    | 13 => block13
    | 14 => block14
    | 15 => block15
    | 16 => block16
    | 17 => block17
    | 18 => block18
    | 19 => block19
    | 20 => block20
    | 21 => block21
    | 22 => block22
    | 23 => block23
    | 24 => block24
    | _ => []
  (xs[sourceIndex % 128]?).getD default

def lookup (sourceIndex : Nat) : List SlotGroup := (rawLookup sourceIndex).groups

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
