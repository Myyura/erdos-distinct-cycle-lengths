module
public import DistinctCycleLengths.V2RawBandGroups

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def masks0_8 : Array Nat := #[141, 86, 219, 35, 174, 117, 248]
def masks0_9 : Array Nat := #[155, 77, 214, 35, 184, 110, 245]
def masks0_10 : Array Nat := #[155, 86, 205, 35, 184, 117, 238]
def masks0_11 : Array Nat := #[155, 77, 214, 38, 189, 107, 240]
def masks0_12 : Array Nat := #[139, 93, 214, 37, 174, 120, 243]
def masks0_13 : Array Nat := #[139, 93, 214, 37, 174, 120, 243]
def masks0_14 : Array Nat := #[139, 76, 199, 55, 188, 123, 240]
def masks0_15 : Array Nat := #[280, 141, 405, 83, 331, 222, 454, 38, 171, 435, 117, 365, 248, 480]

end DistinctCycleLengths.V2K14Moving.GroupChecks
