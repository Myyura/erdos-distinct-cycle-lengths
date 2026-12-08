module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1657
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 287), (336, 330), (305, 311), (255, 259), (295, 291), (299, 290), (289, 290), (304, 311), (289, 276), (242, 252), (351, 344), (294, 284)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1176),[13]⟩,
  ⟨(1167,1181),[22]⟩,
  ⟨(1173,1193),[0]⟩,
  ⟨(1182,1183),[3]⟩,
  ⟨(1184,1190),[1]⟩,
  ⟨(1187,1194),[14]⟩,
  ⟨(1652,1664),[11]⟩,
  ⟨(1675,1679),[10]⟩,
  ⟨(1687,1689),[19]⟩,
  ⟨(1704,1710),[18]⟩,
  ⟨(1732,1767),[6]⟩,
  ⟨(1734,1765),[4]⟩,
  ⟨(1761,1781),[12]⟩,
  ⟨(1765,1770),[25]⟩,
  ⟨(1771,1779),[21]⟩,
  ⟨(1771,1793),[23]⟩,
  ⟨(1775,1793),[2]⟩,
  ⟨(1786,1789),[15]⟩,
  ⟨(1818,1869),[8]⟩,
  ⟨(1835,1874),[9]⟩,
  ⟨(1853,1874),[16]⟩,
  ⟨(1870,1879),[17]⟩,
  ⟨(2321,2348),[26]⟩,
  ⟨(2331,2362),[7]⟩,
  ⟨(2336,2365),[5]⟩,
  ⟨(2362,2396),[24]⟩,
  ⟨(2374,2377),[27]⟩,
  ⟨(2376,2384),[20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1657
