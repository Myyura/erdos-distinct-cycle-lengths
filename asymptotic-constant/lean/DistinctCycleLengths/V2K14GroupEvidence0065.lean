module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R65
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(168, 169), (144, 145), (156, 157), (176, 177), (148, 149), (164, 165), (140, 141), (160, 161), (148, 149), (152, 153), (152, 153), (128, 129)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1208),[8, 26]⟩,
  ⟨(1224,1232),[1]⟩,
  ⟨(1232,1240),[3]⟩,
  ⟨(1440,1450),[2]⟩,
  ⟨(1472,1482),[6]⟩,
  ⟨(1480,1490),[0]⟩,
  ⟨(1504,1514),[25]⟩,
  ⟨(1576,1586),[7]⟩,
  ⟨(1600,1610),[16]⟩,
  ⟨(1624,1634),[14, 18]⟩,
  ⟨(1808,1820),[19]⟩,
  ⟨(1824,1836),[22]⟩,
  ⟨(1832,1844),[10]⟩,
  ⟨(1880,1892),[5]⟩,
  ⟨(2080,2094),[28]⟩,
  ⟨(2088,2102),[4]⟩,
  ⟨(2120,2134),[23, 27]⟩,
  ⟨(2128,2142),[9]⟩,
  ⟨(2160,2174),[12]⟩,
  ⟨(2176,2190),[20]⟩,
  ⟨(2184,2198),[11]⟩,
  ⟨(2432,2448),[15]⟩,
  ⟨(2440,2456),[21]⟩,
  ⟨(2472,2488),[24]⟩,
  ⟨(2488,2504),[13, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R65
