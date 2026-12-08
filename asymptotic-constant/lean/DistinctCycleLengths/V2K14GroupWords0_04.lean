module
public import DistinctCycleLengths.V2RawBandGroups

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def masks0_32 : Array Nat := #[534, 315, 813, 141, 667, 438, 928, 67, 597, 376, 878, 206, 728, 501]
def masks0_33 : Array Nat := #[555, 304, 795, 140, 679, 919, 87, 636, 359, 844, 219, 752, 491, 960]
def masks0_34 : Array Nat := #[555, 283, 816, 167, 652, 444, 919, 87, 636, 332, 871, 240, 731, 491, 960]
def masks0_35 : Array Nat := #[523, 300, 807, 183, 700, 411, 912, 87, 604, 379, 880, 224, 460, 967]
def masks0_36 : Array Nat := #[1126, 563, 1621, 269, 1387, 830, 1880, 139, 1261, 696, 1758, 390, 1504, 949, 2003]
def masks0_37 : Array Nat := #[1100, 555, 1639, 295, 1387, 780, 1856, 215, 1179, 764, 1712, 496, 1468, 987, 1943]
def masks0_38 : Array Nat := #[1067, 588, 1639, 295, 1292, 875, 1856, 215, 1276, 667, 1712, 496, 1499, 956, 1943]
def masks0_39 : Array Nat := #[2118, 1045, 3155, 563, 2677, 1574, 3680, 331, 2317, 1374, 3352, 888, 2878, 1901, 3883, 171, 2285, 1214, 3320, 664, 1677, 3787, 480, 2470, 3507, 979, 2965, 1990, 3968]

end DistinctCycleLengths.V2K14Moving.GroupChecks
