module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1538
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 297), (344, 344), (310, 309), (293, 292), (251, 252), (285, 283), (326, 323), (290, 289), (236, 237), (282, 278), (305, 302), (285, 284)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1133,1137),[22]⟩,
  ⟨(1152,1162),[20]⟩,
  ⟨(1169,1175),[1]⟩,
  ⟨(1171,1174),[3]⟩,
  ⟨(1173,1175),[7]⟩,
  ⟨(1182,1185),[0]⟩,
  ⟨(1626,1632),[11]⟩,
  ⟨(1656,1660),[24]⟩,
  ⟨(1656,1661),[10]⟩,
  ⟨(1686,1689),[23]⟩,
  ⟨(1707,1719),[13]⟩,
  ⟨(1717,1727),[18]⟩,
  ⟨(1737,1740),[8]⟩,
  ⟨(1747,1752),[21]⟩,
  ⟨(1759,1765),[4]⟩,
  ⟨(1759,1767),[26]⟩,
  ⟨(1767,1772),[16]⟩,
  ⟨(1767,1774),[2]⟩,
  ⟨(1828,1835),[14]⟩,
  ⟨(1832,1840),[15]⟩,
  ⟨(1836,1847),[5]⟩,
  ⟨(1840,1852),[6]⟩,
  ⟨(2315,2326),[19]⟩,
  ⟨(2321,2334),[12]⟩,
  ⟨(2322,2329),[9]⟩,
  ⟨(2323,2332),[27]⟩,
  ⟨(2324,2332),[25]⟩,
  ⟨(2355,2363),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1538
