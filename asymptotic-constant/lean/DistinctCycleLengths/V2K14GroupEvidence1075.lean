module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1075
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 243), (276, 257), (276, 305), (288, 323), (288, 275), (319, 314), (319, 314), (319, 314), (319, 314), (319, 314), (319, 314), (319, 314), (319, 338), (319, 314), (319, 314)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1403,1448),[1]⟩,
  ⟨(1448,1451),[29]⟩,
  ⟨(1448,1475),[3]⟩,
  ⟨(1448,1499),[15]⟩,
  ⟨(1504,1509),[0, 7]⟩,
  ⟨(1533,1540),[18]⟩,
  ⟨(1533,1564),[40]⟩,
  ⟨(1570,1595),[44, 50]⟩,
  ⟨(1594,1595),[6, 13]⟩,
  ⟨(1741,1767),[11]⟩,
  ⟨(1765,1767),[2, 16]⟩,
  ⟨(1767,1813),[36]⟩,
  ⟨(1818,1828),[43]⟩,
  ⟨(1828,1842),[5]⟩,
  ⟨(1852,1854),[31]⟩,
  ⟨(1852,1878),[19]⟩,
  ⟨(1884,1914),[8]⟩,
  ⟨(1908,1914),[56]⟩,
  ⟨(2345,2405),[46]⟩,
  ⟨(2369,2405),[4]⟩,
  ⟨(2393,2405),[9, 23]⟩,
  ⟨(2404,2416),[17]⟩,
  ⟨(2404,2440),[33]⟩,
  ⟨(2405,2417),[41, 53]⟩,
  ⟨(2405,2441),[30]⟩,
  ⟨(2405,2465),[22]⟩,
  ⟨(2446,2466),[51]⟩,
  ⟨(2466,2470),[14]⟩,
  ⟨(2482,2490),[39]⟩,
  ⟨(2490,2506),[27]⟩,
  ⟨(2536,2552),[48]⟩,
  ⟨(2659,2724),[10]⟩,
  ⟨(2683,2724),[47, 54]⟩,
  ⟨(2707,2724),[37, 45, 52]⟩,
  ⟨(2723,2730),[32, 38]⟩,
  ⟨(2723,2754),[20, 26]⟩,
  ⟨(2724,2731),[12, 21, 28]⟩,
  ⟨(2724,2755),[24]⟩,
  ⟨(2724,2779),[35, 42]⟩,
  ⟨(2784,2785),[49, 55]⟩,
  ⟨(2796,2809),[25]⟩,
  ⟨(2809,2820),[34]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1075
