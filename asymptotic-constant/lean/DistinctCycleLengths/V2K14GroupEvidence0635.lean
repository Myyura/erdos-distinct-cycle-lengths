module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R635
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 293), (272, 272), (313, 313), (291, 291), (301, 301), (298, 299), (346, 347), (264, 264), (291, 292), (285, 286), (322, 323), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1170),[3]⟩,
  ⟨(1186,1189),[26]⟩,
  ⟨(1188,1189),[1]⟩,
  ⟨(1229,1230),[8]⟩,
  ⟨(1418,1419),[14]⟩,
  ⟨(1446,1447),[18]⟩,
  ⟨(1476,1478),[16]⟩,
  ⟨(1521,1524),[25]⟩,
  ⟨(1534,1536),[7]⟩,
  ⟨(1597,1601),[6]⟩,
  ⟨(1599,1600),[0]⟩,
  ⟨(1599,1601),[2]⟩,
  ⟨(1784,1787),[22]⟩,
  ⟨(1812,1815),[5]⟩,
  ⟨(1815,1817),[10]⟩,
  ⟨(1833,1835),[19]⟩,
  ⟨(2048,2050),[20]⟩,
  ⟨(2065,2067),[23]⟩,
  ⟨(2076,2080),[11]⟩,
  ⟨(2093,2095),[27]⟩,
  ⟨(2093,2096),[28]⟩,
  ⟨(2134,2139),[12]⟩,
  ⟨(2136,2139),[9]⟩,
  ⟨(2141,2144),[4]⟩,
  ⟨(2419,2422),[21]⟩,
  ⟨(2428,2432),[24]⟩,
  ⟨(2431,2433),[15]⟩,
  ⟨(2439,2443),[13]⟩,
  ⟨(2473,2476),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R635
