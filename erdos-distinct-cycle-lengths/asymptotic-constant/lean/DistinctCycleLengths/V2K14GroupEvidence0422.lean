module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R422
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 295), (272, 271), (314, 311), (292, 291), (302, 303), (299, 303), (347, 350), (264, 263), (292, 295), (286, 287), (323, 326), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1172),[3]⟩,
  ⟨(1189,1195),[26]⟩,
  ⟨(1191,1195),[1]⟩,
  ⟨(1232,1235),[8]⟩,
  ⟨(1421,1423),[14]⟩,
  ⟨(1447,1450),[18]⟩,
  ⟨(1480,1486),[16]⟩,
  ⟨(1524,1533),[25]⟩,
  ⟨(1539,1542),[7]⟩,
  ⟨(1601,1612),[6]⟩,
  ⟨(1602,1604),[2]⟩,
  ⟨(1603,1605),[0]⟩,
  ⟨(1788,1793),[22]⟩,
  ⟨(1818,1825),[5]⟩,
  ⟨(1819,1824),[10]⟩,
  ⟨(1837,1840),[19]⟩,
  ⟨(2052,2053),[20]⟩,
  ⟨(2069,2076),[23]⟩,
  ⟨(2082,2092),[11]⟩,
  ⟨(2097,2099),[28]⟩,
  ⟨(2098,2100),[27]⟩,
  ⟨(2141,2155),[12]⟩,
  ⟨(2142,2147),[9]⟩,
  ⟨(2146,2155),[4]⟩,
  ⟨(2424,2429),[21]⟩,
  ⟨(2435,2446),[24]⟩,
  ⟨(2436,2438),[15]⟩,
  ⟨(2446,2454),[13]⟩,
  ⟨(2479,2485),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R422
