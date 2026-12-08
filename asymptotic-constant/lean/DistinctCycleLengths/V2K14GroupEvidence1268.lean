module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1268
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 311), (285, 286), (294, 293), (285, 286), (285, 286), (282, 282), (285, 286), (285, 286), (294, 294), (285, 286), (298, 298), (285, 286), (285, 286), (285, 286), (285, 286)]
def word : Nat → Nat := fun i => (masks0_140[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1148),[11]⟩,
  ⟨(1153,1156),[16, 48]⟩,
  ⟨(1166,1169),[3]⟩,
  ⟨(1175,1176),[1]⟩,
  ⟨(1431,1433),[26]⟩,
  ⟨(1434,1438),[0]⟩,
  ⟨(1710,1716),[36]⟩,
  ⟨(1719,1723),[5]⟩,
  ⟨(1729,1732),[45]⟩,
  ⟨(1742,1745),[7]⟩,
  ⟨(1758,1760),[14]⟩,
  ⟨(1992,1998),[12, 31]⟩,
  ⟨(2001,2005),[10]⟩,
  ⟨(2004,2010),[35]⟩,
  ⟨(2005,2010),[44]⟩,
  ⟨(2013,2017),[6, 37]⟩,
  ⟨(2014,2017),[22, 42]⟩,
  ⟨(2017,2022),[17, 47]⟩,
  ⟨(2018,2023),[8, 27]⟩,
  ⟨(2026,2029),[19]⟩,
  ⟨(2027,2030),[29]⟩,
  ⟨(2030,2035),[4]⟩,
  ⟨(2031,2035),[40]⟩,
  ⟨(2039,2042),[2, 33]⟩,
  ⟨(2052,2054),[15]⟩,
  ⟨(2286,2292),[32]⟩,
  ⟨(2295,2299),[9]⟩,
  ⟨(2302,2307),[18]⟩,
  ⟨(2315,2320),[34]⟩,
  ⟨(2325,2329),[41]⟩,
  ⟨(2575,2582),[25]⟩,
  ⟨(2596,2601),[51]⟩,
  ⟨(2597,2602),[13]⟩,
  ⟨(2600,2607),[39]⟩,
  ⟨(2601,2607),[23]⟩,
  ⟨(2610,2614),[24, 46]⟩,
  ⟨(2613,2619),[20, 50]⟩,
  ⟨(2622,2626),[49]⟩,
  ⟨(2859,2867),[38]⟩,
  ⟨(2878,2883),[21, 43]⟩,
  ⟨(2882,2889),[28]⟩,
  ⟨(2891,2896),[30]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1268
