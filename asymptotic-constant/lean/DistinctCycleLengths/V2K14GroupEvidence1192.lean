module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1192
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 309), (302, 310), (289, 308), (355, 350), (249, 270), (312, 308), (302, 298), (345, 341), (354, 326), (276, 272), (305, 312), (235, 254)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1138,1180),[0]⟩,
  ⟨(1169,1201),[1]⟩,
  ⟨(1219,1236),[23]⟩,
  ⟨(1225,1233),[19]⟩,
  ⟨(1429,1457),[3]⟩,
  ⟨(1430,1444),[6]⟩,
  ⟨(1474,1500),[5]⟩,
  ⟨(1546,1547),[8]⟩,
  ⟨(1559,1592),[27]⟩,
  ⟨(1566,1575),[9]⟩,
  ⟨(1603,1636),[7]⟩,
  ⟨(1604,1606),[15]⟩,
  ⟨(1703,1761),[2]⟩,
  ⟨(1770,1771),[12]⟩,
  ⟨(1891,1904),[22]⟩,
  ⟨(1894,1896),[20]⟩,
  ⟨(1989,2021),[4]⟩,
  ⟨(2061,2080),[26]⟩,
  ⟨(2089,2130),[10]⟩,
  ⟨(2103,2133),[18]⟩,
  ⟨(2106,2123),[28]⟩,
  ⟨(2136,2151),[25]⟩,
  ⟨(2147,2189),[17]⟩,
  ⟨(2164,2170),[16]⟩,
  ⟨(2430,2454),[21]⟩,
  ⟨(2431,2442),[14]⟩,
  ⟨(2439,2442),[11]⟩,
  ⟨(2469,2472),[24]⟩,
  ⟨(2483,2506),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1192
