module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1134
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 274), (270, 269), (280, 284), (304, 308), (280, 284), (299, 294), (304, 308), (328, 318), (236, 226), (318, 322), (280, 284), (380, 370)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1167),[22]⟩,
  ⟨(1167,1169),[3]⟩,
  ⟨(1168,1184),[1]⟩,
  ⟨(1169,1186),[14]⟩,
  ⟨(1202,1214),[13]⟩,
  ⟨(1212,1224),[0]⟩,
  ⟨(1631,1649),[8]⟩,
  ⟨(1674,1678),[12]⟩,
  ⟨(1679,1697),[6]⟩,
  ⟨(1714,1727),[23]⟩,
  ⟨(1722,1726),[10]⟩,
  ⟨(1727,1736),[25]⟩,
  ⟨(1727,1745),[9]⟩,
  ⟨(1737,1746),[16]⟩,
  ⟨(1800,1813),[18]⟩,
  ⟨(1813,1831),[4]⟩,
  ⟨(1818,1822),[11]⟩,
  ⟨(1828,1832),[2]⟩,
  ⟨(1833,1842),[15, 17]⟩,
  ⟨(1896,1909),[19, 21]⟩,
  ⟨(2295,2296),[27]⟩,
  ⟨(2343,2353),[7]⟩,
  ⟨(2358,2391),[24]⟩,
  ⟨(2368,2373),[20]⟩,
  ⟨(2371,2400),[26]⟩,
  ⟨(2429,2439),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1134
