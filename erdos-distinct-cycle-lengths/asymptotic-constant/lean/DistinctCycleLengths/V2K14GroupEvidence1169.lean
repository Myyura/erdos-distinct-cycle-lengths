module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1169
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 326), (308, 298), (300, 326), (268, 270), (280, 258), (324, 326), (336, 338), (276, 266), (336, 362), (253, 238), (320, 322), (336, 314)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1188),[3]⟩,
  ⟨(1201,1204),[26]⟩,
  ⟨(1204,1220),[1, 8]⟩,
  ⟨(1409,1426),[18]⟩,
  ⟨(1442,1468),[16]⟩,
  ⟨(1486,1488),[14]⟩,
  ⟨(1538,1569),[6]⟩,
  ⟨(1552,1622),[7]⟩,
  ⟨(1562,1564),[0]⟩,
  ⟨(1590,1592),[25]⟩,
  ⟨(1598,1600),[2]⟩,
  ⟨(1684,1749),[19]⟩,
  ⟨(1789,1796),[5]⟩,
  ⟨(1880,1892),[10]⟩,
  ⟨(1880,1916),[22]⟩,
  ⟨(1978,2005),[20]⟩,
  ⟨(2090,2093),[27]⟩,
  ⟨(2098,2149),[4]⟩,
  ⟨(2114,2117),[12]⟩,
  ⟨(2126,2129),[28]⟩,
  ⟨(2137,2158),[11]⟩,
  ⟨(2148,2174),[9]⟩,
  ⟨(2150,2172),[23]⟩,
  ⟨(2372,2409),[21]⟩,
  ⟨(2396,2428),[15]⟩,
  ⟨(2449,2484),[13]⟩,
  ⟨(2472,2488),[17]⟩,
  ⟨(2484,2524),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1169
