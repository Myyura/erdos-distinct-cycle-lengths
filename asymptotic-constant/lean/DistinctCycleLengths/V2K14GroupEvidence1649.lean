module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1649
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 329), (273, 289), (332, 322), (247, 247), (281, 270), (331, 332), (339, 338), (244, 243), (335, 303), (290, 284), (351, 317), (320, 354)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1208),[26]⟩,
  ⟨(1174,1183),[8]⟩,
  ⟨(1205,1231),[1]⟩,
  ⟨(1226,1227),[3]⟩,
  ⟨(1409,1454),[16]⟩,
  ⟨(1421,1440),[14]⟩,
  ⟨(1425,1439),[18]⟩,
  ⟨(1539,1579),[7]⟩,
  ⟨(1549,1581),[25]⟩,
  ⟨(1598,1613),[0]⟩,
  ⟨(1615,1620),[2]⟩,
  ⟨(1625,1631),[6]⟩,
  ⟨(1721,1736),[19]⟩,
  ⟨(1827,1854),[22]⟩,
  ⟨(1839,1852),[10]⟩,
  ⟨(1854,1911),[5]⟩,
  ⟨(1972,2018),[20]⟩,
  ⟨(2086,2158),[9]⟩,
  ⟨(2091,2174),[12]⟩,
  ⟨(2105,2128),[27]⟩,
  ⟨(2110,2120),[23]⟩,
  ⟨(2112,2145),[28]⟩,
  ⟨(2122,2141),[11]⟩,
  ⟨(2160,2196),[4]⟩,
  ⟨(2367,2395),[15]⟩,
  ⟨(2390,2401),[21]⟩,
  ⟨(2454,2539),[24]⟩,
  ⟨(2482,2490),[17]⟩,
  ⟨(2488,2532),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1649
