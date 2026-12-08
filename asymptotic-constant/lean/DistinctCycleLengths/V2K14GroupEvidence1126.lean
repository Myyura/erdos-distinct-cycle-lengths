module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1126
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 273), (305, 339), (272, 276), (273, 281), (182, 150), (252, 305), (267, 276), (317, 345), (328, 334), (342, 346), (295, 251), (295, 275)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(891,957),[14]⟩,
  ⟨(931,965),[13]⟩,
  ⟨(1105,1109),[0]⟩,
  ⟨(1107,1109),[2]⟩,
  ⟨(1353,1416),[3]⟩,
  ⟨(1367,1386),[21]⟩,
  ⟨(1462,1516),[15]⟩,
  ⟨(1484,1536),[12]⟩,
  ⟨(1624,1653),[7]⟩,
  ⟨(1628,1662),[1]⟩,
  ⟨(1634,1655),[9]⟩,
  ⟨(1634,1695),[17]⟩,
  ⟨(1649,1650),[8]⟩,
  ⟨(1649,1676),[19]⟩,
  ⟨(1661,1702),[18]⟩,
  ⟨(1913,1958),[6]⟩,
  ⟨(1915,1934),[23]⟩,
  ⟨(1916,1933),[5]⟩,
  ⟨(1918,1969),[4]⟩,
  ⟨(1929,1930),[22]⟩,
  ⟨(1941,1942),[24]⟩,
  ⟨(1981,2073),[16]⟩,
  ⟨(2003,2091),[11]⟩,
  ⟨(2192,2239),[20]⟩,
  ⟨(2199,2208),[10]⟩,
  ⟨(2356,2502),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1126
