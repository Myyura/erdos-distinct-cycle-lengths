module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R962
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 267), (289, 291), (265, 267), (342, 339), (289, 291), (306, 303), (297, 298), (265, 267), (267, 269), (265, 267), (289, 291), (289, 291), (295, 295), (265, 267), (265, 267)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1116),[1, 48]⟩,
  ⟨(1127,1130),[16]⟩,
  ⟨(1146,1151),[11]⟩,
  ⟨(1167,1168),[3]⟩,
  ⟨(1422,1426),[0]⟩,
  ⟨(1428,1433),[26]⟩,
  ⟨(1657,1664),[36]⟩,
  ⟨(1676,1685),[45]⟩,
  ⟨(1705,1712),[14]⟩,
  ⟨(1723,1729),[7]⟩,
  ⟨(1745,1750),[5]⟩,
  ⟨(1911,1923),[29, 31]⟩,
  ⟨(1937,1950),[15, 17, 33, 35]⟩,
  ⟨(1952,1960),[2]⟩,
  ⟨(1958,1967),[27]⟩,
  ⟨(1974,1981),[12, 44]⟩,
  ⟨(2000,2008),[47]⟩,
  ⟨(2006,2015),[22]⟩,
  ⟨(2021,2025),[8, 10, 40, 42]⟩,
  ⟨(2044,2050),[19, 37]⟩,
  ⟨(2059,2060),[4, 6]⟩,
  ⟨(2225,2233),[32]⟩,
  ⟨(2235,2246),[34]⟩,
  ⟨(2253,2263),[41]⟩,
  ⟨(2301,2311),[9]⟩,
  ⟨(2342,2346),[18]⟩,
  ⟨(2489,2505),[24, 25]⟩,
  ⟨(2504,2515),[13, 46]⟩,
  ⟨(2530,2542),[49]⟩,
  ⟨(2536,2549),[23]⟩,
  ⟨(2574,2584),[20, 39]⟩,
  ⟨(2637,2642),[50, 51]⟩,
  ⟨(2802,2811),[28]⟩,
  ⟨(2803,2815),[30]⟩,
  ⟨(2831,2845),[43]⟩,
  ⟨(2872,2880),[38]⟩,
  ⟨(2898,2907),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R962
