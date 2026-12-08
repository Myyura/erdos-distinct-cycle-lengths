module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R956
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (291, 295), (273, 280), (324, 315), (291, 295), (291, 283), (291, 295), (291, 291), (291, 295), (267, 271), (299, 303), (267, 271), (267, 271), (267, 271), (267, 271)]
def word : Nat → Nat := fun i => (masks0_155[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1132),[2, 29]⟩,
  ⟨(1122,1129),[1]⟩,
  ⟨(1124,1136),[48]⟩,
  ⟨(1172,1173),[0]⟩,
  ⟨(1415,1423),[19]⟩,
  ⟨(1422,1432),[6]⟩,
  ⟨(1656,1671),[4]⟩,
  ⟨(1704,1719),[28]⟩,
  ⟨(1706,1726),[24]⟩,
  ⟨(1707,1714),[3]⟩,
  ⟨(1715,1726),[49]⟩,
  ⟨(1941,1953),[13, 37]⟩,
  ⟨(1947,1974),[7, 11]⟩,
  ⟨(1949,1965),[47]⟩,
  ⟨(1955,1986),[17, 21, 41, 45]⟩,
  ⟨(1956,1974),[34]⟩,
  ⟨(1997,2013),[15]⟩,
  ⟨(1998,2001),[8, 12, 32, 36]⟩,
  ⟨(2004,2022),[10]⟩,
  ⟨(2012,2026),[16, 40]⟩,
  ⟨(2053,2054),[14, 18]⟩,
  ⟨(2238,2261),[30]⟩,
  ⟨(2247,2253),[5]⟩,
  ⟨(2249,2268),[50]⟩,
  ⟨(2294,2313),[22]⟩,
  ⟨(2297,2316),[25]⟩,
  ⟨(2481,2516),[35, 39]⟩,
  ⟨(2523,2543),[9, 33]⟩,
  ⟨(2531,2555),[43]⟩,
  ⟨(2538,2564),[38]⟩,
  ⟨(2588,2595),[42, 46]⟩,
  ⟨(2594,2616),[20, 44]⟩,
  ⟨(2789,2807),[51]⟩,
  ⟨(2828,2855),[26]⟩,
  ⟨(2829,2843),[31]⟩,
  ⟨(2831,2858),[27]⟩,
  ⟨(2885,2903),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R956
