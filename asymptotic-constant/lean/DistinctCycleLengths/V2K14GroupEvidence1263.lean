module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1263
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(150, 150), (334, 335), (346, 347), (344, 344), (368, 356), (275, 275), (287, 287), (277, 278), (253, 254), (289, 290), (253, 254), (289, 290)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(933,936),[1]⟩,
  ⟨(954,965),[7]⟩,
  ⟨(1104,1106),[5]⟩,
  ⟨(1108,1112),[24]⟩,
  ⟨(1404,1406),[12]⟩,
  ⟨(1406,1416),[0]⟩,
  ⟨(1531,1534),[3]⟩,
  ⟨(1558,1567),[17]⟩,
  ⟨(1634,1638),[22]⟩,
  ⟨(1645,1648),[8, 14]⟩,
  ⟨(1669,1672),[16]⟩,
  ⟨(1672,1681),[2, 19]⟩,
  ⟨(1720,1729),[4]⟩,
  ⟨(1910,1914),[9]⟩,
  ⟨(1914,1922),[21]⟩,
  ⟨(1934,1938),[18]⟩,
  ⟨(1938,1946),[23]⟩,
  ⟨(1958,1962),[10]⟩,
  ⟨(1962,1970),[6]⟩,
  ⟨(2061,2066),[20]⟩,
  ⟨(2084,2093),[15]⟩,
  ⟨(2199,2204),[11]⟩,
  ⟨(2204,2211),[25]⟩,
  ⟨(2512,2520),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1263
