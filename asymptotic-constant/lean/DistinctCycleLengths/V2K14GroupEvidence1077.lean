module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1077
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 337), (333, 306), (339, 337), (265, 269), (276, 278), (331, 304), (315, 335), (244, 269), (346, 349), (234, 235), (299, 297), (345, 343)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1139,1188),[26]⟩,
  ⟨(1182,1237),[3]⟩,
  ⟨(1218,1223),[1]⟩,
  ⟨(1232,1239),[8]⟩,
  ⟨(1397,1447),[18]⟩,
  ⟨(1415,1417),[16]⟩,
  ⟨(1485,1488),[14]⟩,
  ⟨(1514,1524),[6]⟩,
  ⟨(1562,1565),[25]⟩,
  ⟨(1580,1627),[7]⟩,
  ⟨(1590,1630),[0]⟩,
  ⟨(1618,1631),[2]⟩,
  ⟨(1679,1729),[19]⟩,
  ⟨(1788,1794),[5]⟩,
  ⟨(1900,1908),[22]⟩,
  ⟨(1901,1903),[10]⟩,
  ⟨(1990,1991),[20]⟩,
  ⟨(2066,2067),[12]⟩,
  ⟨(2099,2148),[27]⟩,
  ⟨(2135,2139),[11]⟩,
  ⟨(2136,2140),[28]⟩,
  ⟨(2138,2149),[4]⟩,
  ⟨(2171,2173),[9]⟩,
  ⟨(2186,2190),[23]⟩,
  ⟨(2350,2391),[21]⟩,
  ⟨(2441,2448),[15]⟩,
  ⟨(2453,2491),[17]⟩,
  ⟨(2465,2506),[24]⟩,
  ⟨(2471,2474),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1077
