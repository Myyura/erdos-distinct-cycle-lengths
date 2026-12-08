module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1176
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 343), (341, 354), (158, 140), (268, 269), (268, 264), (315, 343), (335, 318), (268, 264), (256, 257), (292, 291), (267, 270), (311, 277), (292, 286), (297, 288), (253, 281)]
def word : Nat → Nat := fun i => (masks0_161[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(938,961),[7]⟩,
  ⟨(975,988),[26]⟩,
  ⟨(1095,1113),[5]⟩,
  ⟨(1110,1120),[30]⟩,
  ⟨(1116,1128),[22]⟩,
  ⟨(1467,1500),[15]⟩,
  ⟨(1511,1516),[3]⟩,
  ⟨(1611,1614),[0]⟩,
  ⟨(1618,1629),[12]⟩,
  ⟨(1633,1649),[28]⟩,
  ⟨(1635,1647),[24]⟩,
  ⟨(1881,1949),[19]⟩,
  ⟨(1894,1904),[4, 27]⟩,
  ⟨(1902,1916),[8, 14]⟩,
  ⟨(1903,1921),[2]⟩,
  ⟨(1909,1921),[16]⟩,
  ⟨(1909,1931),[37]⟩,
  ⟨(1986,2019),[17]⟩,
  ⟨(2039,2040),[1]⟩,
  ⟨(2168,2233),[21]⟩,
  ⟨(2173,2183),[43]⟩,
  ⟨(2173,2240),[23]⟩,
  ⟨(2183,2240),[42]⟩,
  ⟨(2195,2196),[10, 18, 31, 33, 39]⟩,
  ⟨(2195,2212),[6]⟩,
  ⟨(2201,2202),[40]⟩,
  ⟨(2205,2212),[9, 29]⟩,
  ⟨(2448,2526),[25, 44]⟩,
  ⟨(2453,2533),[45]⟩,
  ⟨(2475,2505),[32]⟩,
  ⟨(2486,2498),[35, 41]⟩,
  ⟨(2497,2503),[11]⟩,
  ⟨(2503,2507),[34]⟩,
  ⟨(2522,2557),[38]⟩,
  ⟨(2574,2579),[20]⟩,
  ⟨(2750,2817),[46]⟩,
  ⟨(2777,2796),[36]⟩,
  ⟨(2913,2963),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1176
