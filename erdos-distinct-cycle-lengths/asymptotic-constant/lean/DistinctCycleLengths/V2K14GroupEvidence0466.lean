module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R466
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 300), (301, 298), (350, 348), (315, 319), (289, 291), (237, 234), (328, 329), (296, 297), (314, 317), (280, 281), (294, 292), (318, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1161,1168),[3]⟩,
  ⟨(1181,1186),[1]⟩,
  ⟨(1218,1224),[26]⟩,
  ⟨(1236,1243),[8]⟩,
  ⟨(1431,1433),[16]⟩,
  ⟨(1448,1451),[14]⟩,
  ⟨(1452,1457),[6]⟩,
  ⟨(1456,1459),[25]⟩,
  ⟨(1543,1545),[18]⟩,
  ⟨(1583,1591),[2]⟩,
  ⟨(1584,1587),[0]⟩,
  ⟨(1609,1613),[7]⟩,
  ⟨(1746,1752),[5]⟩,
  ⟨(1823,1826),[22]⟩,
  ⟨(1826,1833),[19]⟩,
  ⟨(1842,1844),[10]⟩,
  ⟨(2049,2055),[4]⟩,
  ⟨(2053,2057),[23]⟩,
  ⟨(2057,2063),[12]⟩,
  ⟨(2077,2078),[11]⟩,
  ⟨(2125,2126),[20]⟩,
  ⟨(2149,2150),[27]⟩,
  ⟨(2149,2153),[28]⟩,
  ⟨(2191,2194),[9]⟩,
  ⟨(2407,2410),[13]⟩,
  ⟨(2408,2410),[24]⟩,
  ⟨(2432,2434),[15, 21]⟩,
  ⟨(2435,2440),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R466
