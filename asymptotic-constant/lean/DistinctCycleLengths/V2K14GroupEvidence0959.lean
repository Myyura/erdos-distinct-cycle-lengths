module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R959
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 267), (289, 291), (265, 267), (343, 338), (289, 291), (307, 303), (297, 299), (265, 267), (266, 270), (265, 267), (289, 291), (289, 291), (295, 295), (265, 267), (265, 267)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1116),[1, 48]⟩,
  ⟨(1127,1131),[16]⟩,
  ⟨(1146,1152),[11]⟩,
  ⟨(1167,1168),[3]⟩,
  ⟨(1423,1427),[0]⟩,
  ⟨(1428,1433),[26]⟩,
  ⟨(1657,1665),[36]⟩,
  ⟨(1676,1686),[45]⟩,
  ⟨(1705,1713),[14]⟩,
  ⟨(1724,1729),[7]⟩,
  ⟨(1746,1749),[5]⟩,
  ⟨(1910,1924),[29, 31]⟩,
  ⟨(1936,1952),[15, 17, 33, 35]⟩,
  ⟨(1953,1961),[2]⟩,
  ⟨(1958,1967),[27]⟩,
  ⟨(1975,1981),[12, 44]⟩,
  ⟨(2001,2009),[47]⟩,
  ⟨(2006,2015),[22]⟩,
  ⟨(2023,2024),[8, 10, 40, 42]⟩,
  ⟨(2044,2051),[19, 37]⟩,
  ⟨(2060,2061),[4, 6]⟩,
  ⟨(2225,2235),[32]⟩,
  ⟨(2235,2247),[34]⟩,
  ⟨(2254,2263),[41]⟩,
  ⟨(2302,2311),[9]⟩,
  ⟨(2343,2346),[18]⟩,
  ⟨(2488,2506),[24, 25]⟩,
  ⟨(2505,2515),[13, 46]⟩,
  ⟨(2531,2543),[49]⟩,
  ⟨(2536,2549),[23]⟩,
  ⟨(2574,2585),[20, 39]⟩,
  ⟨(2639,2642),[50, 51]⟩,
  ⟨(2803,2812),[28]⟩,
  ⟨(2803,2817),[30]⟩,
  ⟨(2832,2845),[43]⟩,
  ⟨(2873,2880),[38]⟩,
  ⟨(2899,2908),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R959
