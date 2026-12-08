module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1392
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 277), (288, 286), (280, 281), (288, 288), (276, 277), (280, 281), (276, 277), (276, 277), (288, 288), (276, 277), (276, 277), (288, 289), (276, 277), (276, 277), (276, 277)]
def word : Nat → Nat := fun i => (masks0_136[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1117),[1]⟩,
  ⟨(1116,1120),[26, 35]⟩,
  ⟨(1120,1123),[5, 28]⟩,
  ⟨(1400,1402),[0]⟩,
  ⟨(1404,1407),[14]⟩,
  ⟨(1656,1662),[45]⟩,
  ⟨(1684,1686),[3, 30]⟩,
  ⟨(1684,1689),[7, 24]⟩,
  ⟨(1940,1947),[2]⟩,
  ⟨(1948,1954),[4, 19, 31, 40]⟩,
  ⟨(1952,1956),[44]⟩,
  ⟨(1956,1961),[33]⟩,
  ⟨(1960,1963),[6, 17, 29, 42]⟩,
  ⟨(1960,1966),[10, 21]⟩,
  ⟨(1964,1968),[25, 36]⟩,
  ⟨(1968,1970),[15]⟩,
  ⟨(1968,1973),[12, 47]⟩,
  ⟨(1972,1975),[8, 23]⟩,
  ⟨(2224,2231),[18, 43]⟩,
  ⟨(2248,2252),[9, 22]⟩,
  ⟨(2252,2255),[32]⟩,
  ⟨(2492,2501),[46]⟩,
  ⟨(2504,2513),[27, 37]⟩,
  ⟨(2512,2520),[38, 51]⟩,
  ⟨(2520,2524),[34]⟩,
  ⟨(2524,2529),[39, 50]⟩,
  ⟨(2532,2536),[13, 49]⟩,
  ⟨(2788,2794),[20, 41]⟩,
  ⟨(2792,2800),[16]⟩,
  ⟨(2816,2821),[11, 48]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1392
