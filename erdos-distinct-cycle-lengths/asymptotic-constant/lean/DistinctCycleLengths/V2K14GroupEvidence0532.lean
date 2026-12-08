module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R532
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 327), (260, 261), (353, 355), (314, 311), (297, 299), (266, 263), (315, 314), (251, 250), (301, 304), (337, 339), (287, 286), (318, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1173,1174),[1]⟩,
  ⟨(1204,1207),[26]⟩,
  ⟨(1216,1218),[3]⟩,
  ⟨(1230,1236),[8]⟩,
  ⟨(1409,1415),[16]⟩,
  ⟨(1412,1421),[14]⟩,
  ⟨(1423,1425),[25]⟩,
  ⟨(1523,1524),[6]⟩,
  ⟨(1533,1538),[2]⟩,
  ⟨(1582,1585),[18]⟩,
  ⟨(1611,1613),[7]⟩,
  ⟨(1613,1617),[0]⟩,
  ⟨(1746,1747),[22]⟩,
  ⟨(1810,1811),[10]⟩,
  ⟨(1832,1835),[19]⟩,
  ⟨(1869,1870),[5]⟩,
  ⟨(2023,2026),[23]⟩,
  ⟨(2099,2101),[20]⟩,
  ⟨(2107,2117),[28]⟩,
  ⟨(2116,2117),[12]⟩,
  ⟨(2119,2123),[11]⟩,
  ⟨(2123,2125),[4]⟩,
  ⟨(2127,2130),[9]⟩,
  ⟨(2187,2196),[27]⟩,
  ⟨(2374,2375),[15]⟩,
  ⟨(2398,2400),[24]⟩,
  ⟨(2410,2412),[21]⟩,
  ⟨(2428,2434),[17]⟩,
  ⟨(2506,2507),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R532
