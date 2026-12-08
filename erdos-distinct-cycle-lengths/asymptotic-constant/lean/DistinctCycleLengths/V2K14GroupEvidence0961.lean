module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R961
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(322, 320), (254, 252), (275, 279), (334, 335), (323, 327), (285, 281), (305, 307), (321, 320), (298, 296), (314, 312), (316, 319), (331, 335)]
def word : Nat → Nat := fun i => (masks0_76[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1215,1218),[1]⟩,
  ⟨(1230,1231),[10]⟩,
  ⟨(1235,1238),[26]⟩,
  ⟨(1245,1246),[3]⟩,
  ⟨(1415,1417),[7]⟩,
  ⟨(1444,1449),[18]⟩,
  ⟨(1481,1492),[2]⟩,
  ⟨(1508,1516),[14]⟩,
  ⟨(1556,1568),[0]⟩,
  ⟨(1579,1582),[16]⟩,
  ⟨(1607,1613),[23]⟩,
  ⟨(1607,1616),[4]⟩,
  ⟨(1811,1813),[8]⟩,
  ⟨(1816,1824),[5]⟩,
  ⟨(1855,1857),[22]⟩,
  ⟨(1872,1874),[21]⟩,
  ⟨(2103,2112),[11]⟩,
  ⟨(2109,2113),[28]⟩,
  ⟨(2124,2129),[9]⟩,
  ⟨(2156,2158),[20]⟩,
  ⟨(2175,2177),[13]⟩,
  ⟨(2176,2177),[25]⟩,
  ⟨(2176,2180),[6]⟩,
  ⟨(2184,2189),[27]⟩,
  ⟨(2414,2417),[12]⟩,
  ⟨(2426,2435),[24]⟩,
  ⟨(2428,2436),[15]⟩,
  ⟨(2454,2455),[19]⟩,
  ⟨(2489,2496),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R961
