module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1391
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(145, 150), (334, 335), (346, 347), (349, 344), (368, 356), (275, 275), (292, 292), (272, 273), (253, 254), (289, 290), (253, 254), (289, 290)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(933,936),[1]⟩,
  ⟨(954,970),[7]⟩,
  ⟨(1103,1107),[24]⟩,
  ⟨(1109,1111),[5]⟩,
  ⟨(1404,1406),[12]⟩,
  ⟨(1406,1411),[0]⟩,
  ⟨(1536,1539),[3]⟩,
  ⟨(1553,1567),[17]⟩,
  ⟨(1634,1638),[22]⟩,
  ⟨(1645,1648),[8, 14]⟩,
  ⟨(1664,1667),[16]⟩,
  ⟨(1672,1676),[2, 19]⟩,
  ⟨(1725,1729),[4]⟩,
  ⟨(1910,1914),[9]⟩,
  ⟨(1914,1917),[21]⟩,
  ⟨(1929,1933),[18]⟩,
  ⟨(1933,1936),[23]⟩,
  ⟨(1963,1967),[10]⟩,
  ⟨(1967,1970),[6]⟩,
  ⟨(2061,2066),[20]⟩,
  ⟨(2084,2098),[15]⟩,
  ⟨(2199,2201),[25]⟩,
  ⟨(2204,2209),[11]⟩,
  ⟨(2512,2525),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1391
