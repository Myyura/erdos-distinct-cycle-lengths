module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1100
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 338), (286, 297), (368, 364), (320, 322), (257, 244), (312, 310), (250, 251), (342, 343), (342, 337), (252, 256), (335, 335), (273, 275)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1192),[8]⟩,
  ⟨(1186,1187),[26]⟩,
  ⟨(1214,1218),[1]⟩,
  ⟨(1218,1227),[3]⟩,
  ⟨(1422,1427),[6]⟩,
  ⟨(1472,1488),[0]⟩,
  ⟨(1512,1522),[2]⟩,
  ⟨(1554,1566),[16]⟩,
  ⟨(1600,1604),[25]⟩,
  ⟨(1600,1610),[14]⟩,
  ⟨(1612,1620),[7]⟩,
  ⟨(1622,1623),[18]⟩,
  ⟨(1691,1694),[19]⟩,
  ⟨(1847,1864),[5]⟩,
  ⟨(1896,1904),[10]⟩,
  ⟨(1900,1902),[22]⟩,
  ⟨(1970,1971),[4]⟩,
  ⟨(2055,2068),[12]⟩,
  ⟨(2102,2111),[11]⟩,
  ⟨(2144,2152),[23]⟩,
  ⟨(2150,2158),[9]⟩,
  ⟨(2157,2174),[27]⟩,
  ⟨(2160,2161),[20]⟩,
  ⟨(2198,2207),[28]⟩,
  ⟨(2398,2417),[21]⟩,
  ⟨(2406,2408),[15]⟩,
  ⟨(2522,2546),[24]⟩,
  ⟨(2537,2542),[13]⟩,
  ⟨(2538,2540),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1100
