module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R622
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(357, 362), (297, 302), (304, 300), (270, 268), (310, 308), (332, 334), (286, 284), (320, 316), (305, 310), (329, 334), (290, 288), (280, 280)]
def word : Nat → Nat := fun i => (masks0_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1166,1167),[0]⟩,
  ⟨(1218,1221),[1]⟩,
  ⟨(1226,1229),[19]⟩,
  ⟨(1243,1244),[22]⟩,
  ⟨(1454,1455),[10]⟩,
  ⟨(1517,1520),[6]⟩,
  ⟨(1524,1528),[28]⟩,
  ⟨(1552,1558),[5]⟩,
  ⟨(1555,1566),[7]⟩,
  ⟨(1556,1560),[8]⟩,
  ⟨(1585,1600),[3]⟩,
  ⟨(1616,1622),[15]⟩,
  ⟨(1780,1784),[2]⟩,
  ⟨(1832,1838),[11]⟩,
  ⟨(1838,1842),[23]⟩,
  ⟨(1908,1910),[20]⟩,
  ⟨(2060,2062),[9]⟩,
  ⟨(2078,2088),[18]⟩,
  ⟨(2116,2123),[17]⟩,
  ⟨(2131,2134),[27]⟩,
  ⟨(2158,2162),[4]⟩,
  ⟨(2164,2176),[25]⟩,
  ⟨(2165,2170),[26]⟩,
  ⟨(2184,2189),[16]⟩,
  ⟨(2427,2436),[12]⟩,
  ⟨(2451,2460),[24]⟩,
  ⟨(2469,2474),[21]⟩,
  ⟨(2500,2518),[14]⟩,
  ⟨(2513,2520),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R622
