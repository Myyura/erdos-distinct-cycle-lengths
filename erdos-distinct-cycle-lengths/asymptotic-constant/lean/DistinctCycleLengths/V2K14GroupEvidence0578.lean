module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R578
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 342), (284, 283), (315, 316), (345, 345), (278, 276), (254, 253), (340, 341), (268, 268), (229, 231), (334, 336), (337, 339), (342, 340)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1176),[26]⟩,
  ⟨(1187,1188),[3]⟩,
  ⟨(1192,1194),[8]⟩,
  ⟨(1240,1241),[1]⟩,
  ⟨(1430,1431),[25]⟩,
  ⟨(1481,1482),[16]⟩,
  ⟨(1491,1493),[14]⟩,
  ⟨(1571,1575),[7]⟩,
  ⟨(1604,1607),[18]⟩,
  ⟨(1607,1609),[6]⟩,
  ⟨(1615,1617),[0]⟩,
  ⟨(1618,1619),[2]⟩,
  ⟨(1690,1692),[22]⟩,
  ⟨(1860,1862),[5]⟩,
  ⟨(1879,1880),[10]⟩,
  ⟨(1906,1907),[19]⟩,
  ⟨(1993,1997),[23]⟩,
  ⟨(2108,2109),[27]⟩,
  ⟨(2109,2113),[28]⟩,
  ⟨(2117,2121),[12]⟩,
  ⟨(2128,2131),[9, 11]⟩,
  ⟨(2161,2163),[20]⟩,
  ⟨(2171,2174),[4]⟩,
  ⟨(2363,2366),[24]⟩,
  ⟨(2422,2426),[15]⟩,
  ⟨(2498,2502),[13]⟩,
  ⟨(2543,2544),[17]⟩,
  ⟨(2592,2594),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R578
