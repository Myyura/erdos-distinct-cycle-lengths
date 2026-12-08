module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R301
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 272), (268, 270), (293, 295), (268, 270), (293, 295), (352, 347), (293, 295), (293, 295), (300, 300), (268, 270), (315, 311), (268, 270), (268, 270), (301, 303), (268, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1130),[3, 6]⟩,
  ⟨(1162,1168),[28]⟩,
  ⟨(1170,1173),[12]⟩,
  ⟨(1212,1213),[0]⟩,
  ⟨(1420,1424),[25]⟩,
  ⟨(1425,1429),[26]⟩,
  ⟨(1698,1708),[32]⟩,
  ⟨(1706,1713),[15, 18]⟩,
  ⟨(1749,1752),[7]⟩,
  ⟨(1775,1780),[29]⟩,
  ⟨(1934,1947),[27, 35]⟩,
  ⟨(1960,1975),[2, 5, 9, 11]⟩,
  ⟨(1980,1986),[47, 50]⟩,
  ⟨(2006,2014),[17, 21]⟩,
  ⟨(2011,2019),[30, 34]⟩,
  ⟨(2051,2057),[1, 4]⟩,
  ⟨(2057,2058),[40, 42, 46, 49]⟩,
  ⟨(2096,2097),[16, 24]⟩,
  ⟨(2242,2253),[22]⟩,
  ⟨(2282,2291),[44]⟩,
  ⟨(2311,2320),[33, 36]⟩,
  ⟨(2333,2335),[19]⟩,
  ⟨(2520,2537),[31, 38]⟩,
  ⟨(2566,2576),[41, 43]⟩,
  ⟨(2592,2604),[14]⟩,
  ⟨(2597,2609),[37]⟩,
  ⟨(2637,2647),[8, 10]⟩,
  ⟨(2683,2686),[13, 20]⟩,
  ⟨(2818,2831),[51]⟩,
  ⟨(2847,2860),[39]⟩,
  ⟨(2869,2875),[23]⟩,
  ⟨(2895,2903),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R301
