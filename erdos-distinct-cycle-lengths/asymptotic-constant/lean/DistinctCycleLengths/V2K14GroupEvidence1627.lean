module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1627
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 283), (295, 299), (270, 262), (264, 265), (316, 301), (333, 327), (302, 307), (303, 304), (311, 316), (339, 344), (328, 330), (312, 314)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1210),[0]⟩,
  ⟨(1213,1220),[1]⟩,
  ⟨(1214,1222),[19]⟩,
  ⟨(1228,1241),[23]⟩,
  ⟨(1420,1421),[15]⟩,
  ⟨(1438,1440),[8]⟩,
  ⟨(1484,1490),[7]⟩,
  ⟨(1497,1508),[3]⟩,
  ⟨(1534,1542),[5]⟩,
  ⟨(1539,1552),[9]⟩,
  ⟨(1614,1621),[27]⟩,
  ⟨(1614,1622),[6]⟩,
  ⟨(1810,1825),[20]⟩,
  ⟨(1814,1815),[22]⟩,
  ⟨(1817,1840),[2]⟩,
  ⟨(1844,1847),[12]⟩,
  ⟨(2068,2078),[17]⟩,
  ⟨(2087,2096),[10]⟩,
  ⟨(2090,2099),[16]⟩,
  ⟨(2124,2132),[26]⟩,
  ⟨(2148,2158),[18]⟩,
  ⟨(2158,2169),[28]⟩,
  ⟨(2174,2178),[25]⟩,
  ⟨(2175,2178),[4]⟩,
  ⟨(2421,2430),[11]⟩,
  ⟨(2428,2434),[13]⟩,
  ⟨(2429,2430),[21]⟩,
  ⟨(2430,2444),[24]⟩,
  ⟨(2432,2458),[14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1627
