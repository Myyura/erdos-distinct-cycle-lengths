module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R406
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(332, 328), (317, 321), (321, 324), (292, 293), (260, 261), (320, 317), (263, 262), (340, 339), (356, 353), (276, 278), (320, 318), (259, 258)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1165,1167),[8]⟩,
  ⟨(1228,1229),[1]⟩,
  ⟨(1232,1235),[26]⟩,
  ⟨(1234,1240),[3]⟩,
  ⟨(1433,1435),[0]⟩,
  ⟨(1433,1438),[6]⟩,
  ⟨(1480,1483),[2]⟩,
  ⟨(1528,1532),[16]⟩,
  ⟨(1560,1564),[7]⟩,
  ⟨(1561,1562),[18]⟩,
  ⟨(1585,1595),[25]⟩,
  ⟨(1598,1601),[14]⟩,
  ⟨(1690,1691),[19]⟩,
  ⟨(1826,1829),[5]⟩,
  ⟨(1871,1876),[10]⟩,
  ⟨(1916,1917),[22]⟩,
  ⟨(2025,2027),[4]⟩,
  ⟨(2082,2087),[12]⟩,
  ⟨(2126,2134),[20]⟩,
  ⟨(2129,2132),[9]⟩,
  ⟨(2141,2144),[27]⟩,
  ⟨(2152,2156),[11]⟩,
  ⟨(2177,2184),[23]⟩,
  ⟨(2189,2191),[28]⟩,
  ⟨(2372,2375),[15]⟩,
  ⟨(2397,2399),[21]⟩,
  ⟨(2439,2447),[17]⟩,
  ⟨(2469,2476),[13]⟩,
  ⟨(2502,2512),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R406
