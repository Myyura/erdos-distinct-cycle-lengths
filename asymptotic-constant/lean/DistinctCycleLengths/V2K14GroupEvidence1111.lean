module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1111
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(151, 152), (143, 144), (163, 164), (147, 148), (135, 136), (157, 146), (169, 170), (167, 168), (163, 164), (133, 134), (143, 144), (163, 164)]
def word : Nat → Nat := fun i => (masks0_56[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1212),[1]⟩,
  ⟨(1216,1224),[6, 8, 14]⟩,
  ⟨(1424,1438),[3]⟩,
  ⟨(1450,1460),[5]⟩,
  ⟨(1464,1478),[18]⟩,
  ⟨(1552,1566),[26]⟩,
  ⟨(1562,1572),[0]⟩,
  ⟨(1584,1598),[23]⟩,
  ⟨(1586,1596),[7]⟩,
  ⟨(1610,1620),[21]⟩,
  ⟨(1780,1792),[12]⟩,
  ⟨(1844,1856),[4, 16, 22]⟩,
  ⟨(2062,2076),[20]⟩,
  ⟨(2104,2114),[11]⟩,
  ⟨(2112,2122),[2]⟩,
  ⟨(2126,2140),[13]⟩,
  ⟨(2136,2146),[9]⟩,
  ⟨(2150,2164),[28]⟩,
  ⟨(2152,2162),[17]⟩,
  ⟨(2174,2188),[15]⟩,
  ⟨(2408,2424),[27]⟩,
  ⟨(2412,2420),[10]⟩,
  ⟨(2468,2476),[25]⟩,
  ⟨(2476,2484),[24]⟩,
  ⟨(2492,2500),[19]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1111
