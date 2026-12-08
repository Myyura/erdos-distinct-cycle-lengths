module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1168
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 326), (308, 298), (300, 326), (266, 271), (281, 259), (324, 326), (336, 338), (276, 266), (336, 362), (253, 236), (320, 322), (335, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1186),[3]⟩,
  ⟨(1201,1202),[26]⟩,
  ⟨(1205,1221),[1]⟩,
  ⟨(1208,1218),[8]⟩,
  ⟨(1407,1425),[18]⟩,
  ⟨(1444,1467),[16]⟩,
  ⟨(1486,1487),[14]⟩,
  ⟨(1538,1568),[6]⟩,
  ⟨(1550,1623),[7]⟩,
  ⟨(1564,1565),[0]⟩,
  ⟨(1591,1592),[25]⟩,
  ⟨(1599,1600),[2]⟩,
  ⟨(1686,1747),[19]⟩,
  ⟨(1790,1795),[5]⟩,
  ⟨(1877,1895),[10]⟩,
  ⟨(1880,1916),[22]⟩,
  ⟨(1978,2004),[20]⟩,
  ⟨(2091,2093),[27]⟩,
  ⟨(2099,2149),[4]⟩,
  ⟨(2114,2116),[12]⟩,
  ⟨(2126,2128),[28]⟩,
  ⟨(2135,2157),[11]⟩,
  ⟨(2147,2176),[9]⟩,
  ⟨(2153,2172),[23]⟩,
  ⟨(2373,2406),[21]⟩,
  ⟨(2400,2426),[15]⟩,
  ⟨(2446,2485),[13]⟩,
  ⟨(2469,2491),[17]⟩,
  ⟨(2485,2525),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1168
