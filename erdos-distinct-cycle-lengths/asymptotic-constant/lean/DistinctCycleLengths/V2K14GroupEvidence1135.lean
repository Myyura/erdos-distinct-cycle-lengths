module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1135
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 343), (341, 354), (158, 135), (268, 269), (268, 269), (339, 343), (336, 337), (268, 264), (256, 257), (292, 293), (256, 269), (297, 298), (292, 291), (292, 293), (265, 269)]
def word : Nat → Nat := fun i => (masks0_161[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(972,978),[7]⟩,
  ⟨(975,990),[26]⟩,
  ⟨(1105,1108),[5]⟩,
  ⟨(1110,1129),[22]⟩,
  ⟨(1120,1122),[30]⟩,
  ⟨(1488,1511),[15]⟩,
  ⟨(1511,1526),[3]⟩,
  ⟨(1621,1624),[0]⟩,
  ⟨(1623,1631),[12]⟩,
  ⟨(1634,1648),[24]⟩,
  ⟨(1644,1645),[28]⟩,
  ⟨(1901,1917),[4]⟩,
  ⟨(1903,1917),[27]⟩,
  ⟨(1910,1920),[14]⟩,
  ⟨(1910,1929),[2]⟩,
  ⟨(1915,1925),[19]⟩,
  ⟨(1922,1925),[16]⟩,
  ⟨(1922,1927),[37]⟩,
  ⟨(1924,1925),[8]⟩,
  ⟨(2012,2030),[17]⟩,
  ⟨(2035,2049),[1]⟩,
  ⟨(2170,2188),[43]⟩,
  ⟨(2200,2203),[18]⟩,
  ⟨(2202,2203),[39]⟩,
  ⟨(2204,2212),[21]⟩,
  ⟨(2205,2208),[31]⟩,
  ⟨(2205,2217),[10]⟩,
  ⟨(2207,2215),[40]⟩,
  ⟨(2207,2217),[33]⟩,
  ⟨(2212,2220),[6]⟩,
  ⟨(2214,2220),[29]⟩,
  ⟨(2214,2229),[9]⟩,
  ⟨(2216,2217),[23]⟩,
  ⟨(2216,2219),[42]⟩,
  ⟨(2492,2497),[25]⟩,
  ⟨(2494,2497),[44]⟩,
  ⟨(2494,2504),[41]⟩,
  ⟨(2494,2513),[32]⟩,
  ⟨(2499,2509),[45]⟩,
  ⟨(2508,2509),[35]⟩,
  ⟨(2516,2520),[11]⟩,
  ⟨(2518,2520),[34]⟩,
  ⟨(2548,2570),[38]⟩,
  ⟨(2561,2592),[20]⟩,
  ⟨(2788,2796),[46]⟩,
  ⟨(2798,2813),[36]⟩,
  ⟨(2939,2974),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1135
