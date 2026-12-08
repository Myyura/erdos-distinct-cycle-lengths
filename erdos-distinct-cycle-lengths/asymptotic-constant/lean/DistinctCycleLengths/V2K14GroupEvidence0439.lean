module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R439
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 301), (259, 256), (343, 341), (311, 308), (319, 315), (336, 338), (344, 346), (328, 330), (236, 239), (307, 304), (304, 304), (311, 307)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1177),[8]⟩,
  ⟨(1176,1185),[1]⟩,
  ⟨(1215,1219),[26]⟩,
  ⟨(1239,1245),[3]⟩,
  ⟨(1515,1518),[25]⟩,
  ⟨(1533,1537),[14]⟩,
  ⟨(1535,1537),[7]⟩,
  ⟨(1554,1561),[2]⟩,
  ⟨(1584,1592),[18]⟩,
  ⟨(1595,1598),[16]⟩,
  ⟨(1599,1602),[6]⟩,
  ⟨(1610,1620),[0]⟩,
  ⟨(1715,1724),[10]⟩,
  ⟨(1846,1850),[22]⟩,
  ⟨(1903,1912),[5]⟩,
  ⟨(1910,1920),[19]⟩,
  ⟨(2081,2088),[28]⟩,
  ⟨(2086,2092),[23]⟩,
  ⟨(2092,2096),[11]⟩,
  ⟨(2109,2116),[9]⟩,
  ⟨(2137,2147),[27]⟩,
  ⟨(2154,2157),[12]⟩,
  ⟨(2158,2171),[20]⟩,
  ⟨(2167,2179),[4]⟩,
  ⟨(2442,2451),[13]⟩,
  ⟨(2456,2467),[21]⟩,
  ⟨(2513,2514),[24]⟩,
  ⟨(2541,2551),[15]⟩,
  ⟨(2575,2580),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R439
