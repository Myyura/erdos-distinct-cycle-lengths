module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1154
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 246), (247, 243), (343, 337), (319, 320), (300, 296), (285, 287), (307, 337), (331, 327), (319, 325), (309, 273), (331, 308), (333, 335)]
def word : Nat → Nat := fun i => (masks0_46[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[7]⟩,
  ⟨(1197,1259),[5]⟩,
  ⟨(1214,1225),[0]⟩,
  ⟨(1224,1232),[18]⟩,
  ⟨(1419,1431),[3]⟩,
  ⟨(1423,1431),[14]⟩,
  ⟨(1430,1434),[1]⟩,
  ⟨(1555,1561),[21]⟩,
  ⟨(1560,1561),[2]⟩,
  ⟨(1568,1623),[28]⟩,
  ⟨(1575,1592),[10]⟩,
  ⟨(1602,1603),[22]⟩,
  ⟨(1732,1733),[8]⟩,
  ⟨(1819,1884),[6]⟩,
  ⟨(1842,1856),[25]⟩,
  ⟨(1873,1875),[16]⟩,
  ⟨(1980,2052),[19]⟩,
  ⟨(2110,2179),[20]⟩,
  ⟨(2112,2182),[27]⟩,
  ⟨(2125,2131),[11]⟩,
  ⟨(2134,2136),[9]⟩,
  ⟨(2141,2158),[4]⟩,
  ⟨(2145,2158),[15]⟩,
  ⟨(2172,2173),[12]⟩,
  ⟨(2337,2392),[13]⟩,
  ⟨(2382,2395),[26]⟩,
  ⟨(2436,2441),[24]⟩,
  ⟨(2493,2497),[23]⟩,
  ⟨(2497,2498),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1154
