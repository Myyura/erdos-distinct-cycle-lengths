module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1512
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 281), (330, 333), (338, 339), (335, 338), (327, 330), (337, 333), (329, 336), (279, 277), (334, 331), (280, 280), (336, 340), (281, 286)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1229),[15]⟩,
  ⟨(1221,1230),[26]⟩,
  ⟨(1222,1236),[0]⟩,
  ⟨(1226,1242),[6]⟩,
  ⟨(1606,1617),[1]⟩,
  ⟨(1606,1621),[8]⟩,
  ⟨(1610,1616),[22]⟩,
  ⟨(1612,1619),[13]⟩,
  ⟨(1612,1625),[7]⟩,
  ⟨(1614,1618),[17]⟩,
  ⟨(1614,1621),[3]⟩,
  ⟨(1622,1631),[2]⟩,
  ⟨(1886,1906),[5]⟩,
  ⟨(1890,1903),[16]⟩,
  ⟨(1892,1896),[11]⟩,
  ⟨(1896,1903),[25]⟩,
  ⟨(2156,2174),[23]⟩,
  ⟨(2160,2179),[4]⟩,
  ⟨(2162,2172),[27]⟩,
  ⟨(2168,2180),[20]⟩,
  ⟨(2174,2184),[19]⟩,
  ⟨(2178,2186),[28]⟩,
  ⟨(2180,2195),[14]⟩,
  ⟨(2182,2194),[18]⟩,
  ⟨(2554,2573),[21]⟩,
  ⟨(2556,2567),[24]⟩,
  ⟨(2558,2578),[10]⟩,
  ⟨(2562,2570),[12]⟩,
  ⟨(2666,2680),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1512
