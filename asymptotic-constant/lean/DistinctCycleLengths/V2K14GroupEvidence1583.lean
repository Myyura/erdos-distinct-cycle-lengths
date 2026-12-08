module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1583
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 313), (314, 317), (369, 378), (275, 272), (304, 313), (255, 249), (317, 322), (275, 274), (287, 283), (290, 294), (295, 303), (303, 302)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1170),[8]⟩,
  ⟨(1176,1181),[14]⟩,
  ⟨(1205,1221),[6]⟩,
  ⟨(1228,1238),[3]⟩,
  ⟨(1404,1411),[16]⟩,
  ⟨(1411,1415),[24]⟩,
  ⟨(1422,1424),[25]⟩,
  ⟨(1485,1495),[1]⟩,
  ⟨(1562,1574),[21]⟩,
  ⟨(1565,1568),[7]⟩,
  ⟨(1575,1601),[5]⟩,
  ⟨(1610,1628),[0]⟩,
  ⟨(1768,1787),[12]⟩,
  ⟨(1780,1781),[18]⟩,
  ⟨(1800,1802),[22]⟩,
  ⟨(1853,1871),[2]⟩,
  ⟨(2019,2026),[19]⟩,
  ⟨(2039,2046),[10]⟩,
  ⟨(2050,2055),[11]⟩,
  ⟨(2100,2110),[4]⟩,
  ⟨(2122,2151),[20]⟩,
  ⟨(2133,2151),[28]⟩,
  ⟨(2136,2145),[13]⟩,
  ⟨(2157,2178),[15]⟩,
  ⟨(2399,2419),[27]⟩,
  ⟨(2400,2406),[26]⟩,
  ⟨(2406,2413),[17]⟩,
  ⟨(2416,2437),[9]⟩,
  ⟨(2419,2435),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1583
