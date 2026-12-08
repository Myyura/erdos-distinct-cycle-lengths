module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1803
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 319), (317, 319), (317, 319), (317, 319), (147, 144), (197, 193), (197, 193), (359, 356), (359, 356), (310, 308), (310, 308), (310, 308), (310, 308), (317, 319), (317, 319), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1268,1276),[57, 100, 143]⟩,
  ⟨(1466,1471),[6, 13, 44, 50]⟩,
  ⟨(1564,1567),[18, 40]⟩,
  ⟨(1692,1710),[56]⟩,
  ⟨(1802,1804),[8]⟩,
  ⟨(1898,1902),[19, 31]⟩,
  ⟨(1924,1929),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1925,1930),[0, 7, 144, 150]⟩,
  ⟨(2209,2211),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2210,2212),[5, 43, 149, 176]⟩,
  ⟨(2368,2372),[48]⟩,
  ⟨(2466,2468),[27, 39]⟩,
  ⟨(2562,2563),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2563,2564),[58, 64, 101, 107]⟩,
  ⟨(2775,2779),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2776,2780),[14, 51, 155, 181]⟩,
  ⟨(2799,2804),[25, 34]⟩,
  ⟨(2825,2831),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2845,2847),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2846,2848),[63, 90, 106, 133]⟩,
  ⟨(2922,2930),[17, 33, 158, 169]⟩,
  ⟨(3057,3064),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3058,3065),[49, 55, 180, 185]⟩,
  ⟨(3110,3113),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3207,3212),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3409,3417),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3410,3418),[69, 95, 112, 138]⟩,
  ⟨(3463,3465),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3560,3564),[72, 83, 115, 126]⟩,
  ⟨(3691,3702),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3692,3703),[94, 99, 137, 142]⟩,
  ⟨(3747,3748),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3845,3846),[73, 78, 82, 87, 116, 121, 125, 130]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 186 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 186 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1803
