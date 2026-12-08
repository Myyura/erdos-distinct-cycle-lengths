module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1273
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 270), (293, 294), (287, 287), (293, 314), (293, 294), (287, 287), (269, 270), (254, 278), (311, 287), (293, 294), (335, 311), (285, 286), (269, 270), (285, 286), (269, 270)]
def word : Nat → Nat := fun i => (masks0_149[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1156),[0]⟩,
  ⟨(1124,1128),[3]⟩,
  ⟨(1159,1161),[23]⟩,
  ⟨(1160,1162),[28]⟩,
  ⟨(1162,1208),[42]⟩,
  ⟨(1400,1421),[12]⟩,
  ⟨(1403,1427),[1]⟩,
  ⟨(1647,1696),[4]⟩,
  ⟨(1697,1701),[37]⟩,
  ⟨(1698,1702),[31]⟩,
  ⟨(1736,1782),[14]⟩,
  ⟨(1760,1761),[24]⟩,
  ⟨(1926,1955),[2, 6, 34]⟩,
  ⟨(1988,2007),[8, 22, 26, 36, 40, 50]⟩,
  ⟨(1989,2010),[20]⟩,
  ⟨(1989,2015),[5, 29, 33]⟩,
  ⟨(1992,2016),[7, 11, 21, 35]⟩,
  ⟨(2049,2073),[15, 19, 43]⟩,
  ⟨(2221,2270),[32]⟩,
  ⟨(2271,2275),[9]⟩,
  ⟨(2276,2320),[17]⟩,
  ⟨(2298,2301),[27, 38]⟩,
  ⟨(2512,2543),[30]⟩,
  ⟨(2576,2593),[48]⟩,
  ⟨(2577,2596),[16, 44, 46]⟩,
  ⟨(2578,2604),[25, 39, 47, 49]⟩,
  ⟨(2637,2659),[45]⟩,
  ⟨(2809,2815),[13]⟩,
  ⟨(2836,2841),[41]⟩,
  ⟨(2843,2844),[18]⟩,
  ⟨(2872,2875),[10, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1273
