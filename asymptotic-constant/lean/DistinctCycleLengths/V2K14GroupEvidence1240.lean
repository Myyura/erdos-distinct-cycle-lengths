module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1240
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 275), (283, 279), (283, 279), (283, 303), (283, 279), (283, 303), (283, 279), (283, 279), (283, 279), (279, 251), (327, 323), (283, 279), (283, 279), (279, 275), (279, 275)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1124),[0, 2, 28]⟩,
  ⟨(1156,1172),[27, 42]⟩,
  ⟨(1415,1419),[3, 7]⟩,
  ⟨(1666,1690),[1, 29, 41]⟩,
  ⟨(1714,1738),[26]⟩,
  ⟨(1738,1762),[14]⟩,
  ⟨(1921,1973),[35, 36, 37]⟩,
  ⟨(1969,1973),[4, 5, 6, 8, 9, 10, 31, 32, 33]⟩,
  ⟨(1969,2021),[43]⟩,
  ⟨(2017,2021),[17, 18, 19, 21, 22, 23, 47]⟩,
  ⟨(2224,2256),[30, 40]⟩,
  ⟨(2256,2272),[12]⟩,
  ⟨(2272,2304),[25]⟩,
  ⟨(2304,2320),[15]⟩,
  ⟨(2471,2531),[38]⟩,
  ⟨(2519,2531),[34]⟩,
  ⟨(2519,2579),[44, 45, 46]⟩,
  ⟨(2567,2579),[20, 24, 48, 49, 50]⟩,
  ⟨(2782,2822),[39]⟩,
  ⟨(2822,2830),[11, 13]⟩,
  ⟨(2830,2870),[51]⟩,
  ⟨(2870,2878),[16]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1240
