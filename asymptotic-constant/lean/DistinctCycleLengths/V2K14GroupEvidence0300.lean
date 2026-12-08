module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R300
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 271), (268, 270), (292, 294), (268, 270), (292, 294), (353, 348), (292, 294), (292, 294), (300, 300), (268, 270), (316, 312), (268, 270), (268, 270), (300, 302), (268, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1128),[3, 6]⟩,
  ⟨(1160,1166),[28]⟩,
  ⟨(1168,1171),[12]⟩,
  ⟨(1212,1213),[0]⟩,
  ⟨(1420,1424),[25]⟩,
  ⟨(1425,1429),[26]⟩,
  ⟨(1696,1706),[32]⟩,
  ⟨(1704,1711),[15, 18]⟩,
  ⟨(1749,1752),[7]⟩,
  ⟨(1773,1778),[29]⟩,
  ⟨(1932,1945),[27, 35]⟩,
  ⟨(1956,1971),[2, 5, 9, 11]⟩,
  ⟨(1980,1986),[47, 50]⟩,
  ⟨(2004,2012),[17, 21]⟩,
  ⟨(2009,2017),[30, 34]⟩,
  ⟨(2049,2055),[1, 4]⟩,
  ⟨(2057,2058),[40, 42, 46, 49]⟩,
  ⟨(2096,2097),[16, 24]⟩,
  ⟨(2240,2251),[22]⟩,
  ⟨(2280,2289),[44]⟩,
  ⟨(2309,2318),[33, 36]⟩,
  ⟨(2333,2335),[19]⟩,
  ⟨(2516,2533),[31, 38]⟩,
  ⟨(2564,2574),[41, 43]⟩,
  ⟨(2588,2600),[14]⟩,
  ⟨(2593,2605),[37]⟩,
  ⟨(2633,2643),[8, 10]⟩,
  ⟨(2681,2684),[13, 20]⟩,
  ⟨(2816,2829),[51]⟩,
  ⟨(2845,2858),[39]⟩,
  ⟨(2869,2875),[23]⟩,
  ⟨(2893,2901),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R300
