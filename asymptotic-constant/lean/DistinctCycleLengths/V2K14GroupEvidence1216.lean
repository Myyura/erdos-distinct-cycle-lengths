module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1216
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 141), (148, 149), (130, 131), (144, 133), (160, 161), (166, 173), (164, 165), (152, 153), (156, 157), (168, 157), (164, 165), (144, 145)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1196),[0]⟩,
  ⟨(1208,1248),[19]⟩,
  ⟨(1224,1232),[1]⟩,
  ⟨(1232,1240),[23]⟩,
  ⟨(1414,1428),[8]⟩,
  ⟨(1446,1460),[15]⟩,
  ⟨(1506,1508),[7]⟩,
  ⟨(1510,1524),[3]⟩,
  ⟨(1534,1548),[5]⟩,
  ⟨(1578,1580),[9]⟩,
  ⟨(1610,1612),[6, 27]⟩,
  ⟨(1796,1832),[20]⟩,
  ⟨(1808,1832),[2]⟩,
  ⟨(1832,1856),[22]⟩,
  ⟨(1836,1872),[12]⟩,
  ⟨(2082,2092),[10]⟩,
  ⟨(2090,2100),[26]⟩,
  ⟨(2114,2124),[17, 28]⟩,
  ⟨(2116,2118),[16]⟩,
  ⟨(2180,2182),[4, 25]⟩,
  ⟨(2188,2190),[18]⟩,
  ⟨(2396,2416),[21]⟩,
  ⟨(2424,2456),[14]⟩,
  ⟨(2444,2464),[13]⟩,
  ⟨(2452,2472),[11]⟩,
  ⟨(2464,2492),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1216
