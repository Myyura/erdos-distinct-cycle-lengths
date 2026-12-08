module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R545
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 295), (280, 282), (304, 306), (280, 282), (304, 306), (312, 307), (304, 306), (304, 306), (296, 296), (280, 282), (280, 276), (280, 282), (280, 282), (312, 314), (280, 282)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1176),[3, 6]⟩,
  ⟨(1180,1183),[12]⟩,
  ⟨(1191,1192),[0]⟩,
  ⟨(1192,1198),[28]⟩,
  ⟨(1432,1436),[25]⟩,
  ⟨(1444,1448),[26]⟩,
  ⟨(1740,1747),[15, 18]⟩,
  ⟨(1752,1755),[7]⟩,
  ⟨(1752,1762),[32]⟩,
  ⟨(1792,1797),[29]⟩,
  ⟨(2000,2006),[47, 50]⟩,
  ⟨(2012,2025),[27, 35]⟩,
  ⟨(2040,2041),[40, 42, 46, 49]⟩,
  ⟨(2040,2048),[17, 21]⟩,
  ⟨(2052,2060),[30, 34]⟩,
  ⟨(2052,2067),[2, 5, 9, 11]⟩,
  ⟨(2063,2064),[16, 24]⟩,
  ⟨(2076,2082),[1, 4]⟩,
  ⟨(2300,2311),[22]⟩,
  ⟨(2324,2326),[19]⟩,
  ⟨(2324,2333),[44]⟩,
  ⟨(2352,2361),[33, 36]⟩,
  ⟨(2608,2618),[41, 43]⟩,
  ⟨(2620,2637),[31, 38]⟩,
  ⟨(2648,2660),[14]⟩,
  ⟨(2660,2672),[37]⟩,
  ⟨(2672,2675),[13, 20]⟩,
  ⟨(2684,2694),[8, 10]⟩,
  ⟨(2884,2890),[23]⟩,
  ⟨(2884,2897),[51]⟩,
  ⟨(2912,2925),[39]⟩,
  ⟨(2924,2932),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R545
