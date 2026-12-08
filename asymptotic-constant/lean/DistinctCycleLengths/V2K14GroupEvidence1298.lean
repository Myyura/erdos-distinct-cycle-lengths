module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1298
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 278), (333, 329), (333, 328), (309, 329), (333, 353), (297, 317), (284, 278), (260, 278), (333, 329), (285, 280), (333, 329), (286, 289)]
def word : Nat → Nat := fun i => (masks0_50[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1188),[6]⟩,
  ⟨(1186,1214),[15]⟩,
  ⟨(1223,1253),[24]⟩,
  ⟨(1235,1239),[3]⟩,
  ⟨(1485,1566),[16]⟩,
  ⟨(1533,1566),[0]⟩,
  ⟨(1534,1543),[4]⟩,
  ⟨(1542,1543),[7, 22]⟩,
  ⟨(1544,1569),[11]⟩,
  ⟨(1580,1581),[1]⟩,
  ⟨(1594,1629),[10]⟩,
  ⟨(1745,1771),[27]⟩,
  ⟨(1853,1855),[2]⟩,
  ⟨(1853,1897),[19]⟩,
  ⟨(1889,1911),[9]⟩,
  ⟨(2054,2099),[20]⟩,
  ⟨(2100,2137),[17]⟩,
  ⟨(2101,2164),[21]⟩,
  ⟨(2112,2125),[26]⟩,
  ⟨(2149,2164),[5]⟩,
  ⟨(2162,2163),[14, 28]⟩,
  ⟨(2162,2185),[25]⟩,
  ⟨(2410,2450),[23]⟩,
  ⟨(2411,2429),[12]⟩,
  ⟨(2471,2513),[18]⟩,
  ⟨(2508,2552),[8]⟩,
  ⟨(2556,2594),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1298
