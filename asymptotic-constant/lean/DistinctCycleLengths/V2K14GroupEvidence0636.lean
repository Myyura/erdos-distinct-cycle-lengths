module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R636
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 294), (272, 271), (314, 312), (292, 291), (301, 302), (297, 300), (345, 348), (264, 263), (290, 292), (285, 286), (322, 324), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1169),[3]⟩,
  ⟨(1184,1189),[26]⟩,
  ⟨(1188,1191),[1]⟩,
  ⟨(1229,1231),[8]⟩,
  ⟨(1418,1419),[14]⟩,
  ⟨(1446,1448),[18]⟩,
  ⟨(1476,1480),[16]⟩,
  ⟨(1519,1525),[25]⟩,
  ⟨(1534,1537),[7]⟩,
  ⟨(1595,1604),[6]⟩,
  ⟨(1599,1601),[2]⟩,
  ⟨(1599,1602),[0]⟩,
  ⟨(1782,1786),[22]⟩,
  ⟨(1812,1818),[5]⟩,
  ⟨(1815,1818),[10]⟩,
  ⟨(1833,1836),[19]⟩,
  ⟨(2049,2050),[20]⟩,
  ⟨(2063,2068),[23]⟩,
  ⟨(2074,2082),[11]⟩,
  ⟨(2093,2094),[28]⟩,
  ⟨(2093,2095),[27]⟩,
  ⟨(2132,2143),[12]⟩,
  ⟨(2136,2140),[9]⟩,
  ⟨(2139,2147),[4]⟩,
  ⟨(2419,2423),[21]⟩,
  ⟨(2426,2435),[24]⟩,
  ⟨(2431,2433),[15]⟩,
  ⟨(2439,2445),[13]⟩,
  ⟨(2473,2478),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R636
