module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R694
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (298, 299), (297, 295), (350, 349), (269, 270), (331, 333), (279, 278), (322, 323), (301, 302), (298, 299), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1193),[8]⟩,
  ⟨(1200,1202),[26]⟩,
  ⟨(1207,1209),[1]⟩,
  ⟨(1224,1226),[3]⟩,
  ⟨(1419,1421),[0]⟩,
  ⟨(1480,1482),[2]⟩,
  ⟨(1516,1518),[6]⟩,
  ⟨(1528,1531),[7]⟩,
  ⟨(1562,1566),[25]⟩,
  ⟨(1570,1571),[18]⟩,
  ⟨(1605,1608),[14]⟩,
  ⟨(1608,1611),[16]⟩,
  ⟨(1790,1791),[19]⟩,
  ⟨(1828,1830),[22]⟩,
  ⟨(1835,1837),[5]⟩,
  ⟨(1861,1862),[10]⟩,
  ⟨(2051,2055),[4]⟩,
  ⟨(2063,2065),[27]⟩,
  ⟨(2097,2103),[23]⟩,
  ⟨(2124,2126),[28]⟩,
  ⟨(2129,2130),[9]⟩,
  ⟨(2161,2164),[11]⟩,
  ⟨(2164,2167),[12]⟩,
  ⟨(2170,2171),[20]⟩,
  ⟨(2418,2419),[15]⟩,
  ⟨(2439,2441),[24]⟩,
  ⟨(2459,2460),[21]⟩,
  ⟨(2489,2490),[13]⟩,
  ⟨(2490,2491),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R694
