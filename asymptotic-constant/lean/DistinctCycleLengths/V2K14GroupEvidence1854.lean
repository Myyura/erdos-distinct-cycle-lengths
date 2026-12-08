module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1854
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 310), (311, 310), (311, 310), (311, 310), (212, 214), (212, 214), (202, 212), (287, 286), (287, 286), (287, 286), (287, 286), (287, 286), (287, 286), (311, 310), (311, 310), (299, 298), (299, 298), (299, 298), (299, 298), (299, 298), (299, 298)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1240,1244),[57, 100, 143]⟩,
  ⟨(1466,1471),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1740,1746),[8, 19, 31]⟩,
  ⟨(1788,1794),[56]⟩,
  ⟨(1909,1916),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1918,1919),[1, 29, 102, 123]⟩,
  ⟨(2208,2214),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2216,2218),[11, 16, 110, 114]⟩,
  ⟨(2336,2344),[27, 39, 48]⟩,
  ⟨(2531,2536),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2538,2541),[59, 80, 145, 166]⟩,
  ⟨(2610,2619),[25, 34]⟩,
  ⟨(2782,2786),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2788,2792),[4, 23, 105, 119]⟩,
  ⟨(2806,2810),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2812,2816),[41, 46, 131, 135]⟩,
  ⟨(2830,2834),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2836,2840),[67, 71, 153, 157]⟩,
  ⟨(3081,3084),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3086,3091),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3105,3108),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3110,3115),[28, 54, 122, 141]⟩,
  ⟨(3404,3406),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3408,3414),[62, 76, 148, 162]⟩,
  ⟨(3428,3430),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3432,3438),[88, 92, 174, 178]⟩,
  ⟨(3703,3704),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3706,3713),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3727,3728),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3730,3737),[79, 98, 165, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1854
