module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R54
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 144), (126, 122), (176, 177), (148, 147), (168, 167), (174, 170), (168, 165), (164, 164), (124, 122), (144, 145), (152, 152), (160, 162)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1172),[1]⟩,
  ⟨(1192,1200),[26]⟩,
  ⟨(1196,1200),[8]⟩,
  ⟨(1228,1240),[3]⟩,
  ⟨(1494,1504),[14]⟩,
  ⟨(1510,1512),[7]⟩,
  ⟨(1540,1548),[25]⟩,
  ⟨(1544,1554),[18]⟩,
  ⟨(1556,1564),[2]⟩,
  ⟨(1588,1596),[6]⟩,
  ⟨(1600,1612),[16]⟩,
  ⟨(1624,1630),[0]⟩,
  ⟨(1698,1700),[10]⟩,
  ⟨(1840,1864),[22]⟩,
  ⟨(1900,1904),[19]⟩,
  ⟨(1908,1910),[5]⟩,
  ⟨(2030,2048),[11]⟩,
  ⟨(2088,2092),[28]⟩,
  ⟨(2102,2112),[23]⟩,
  ⟨(2104,2124),[9]⟩,
  ⟨(2136,2156),[12]⟩,
  ⟨(2148,2156),[20]⟩,
  ⟨(2150,2160),[4]⟩,
  ⟨(2152,2162),[27]⟩,
  ⟨(2402,2404),[21]⟩,
  ⟨(2436,2438),[13]⟩,
  ⟨(2522,2532),[24]⟩,
  ⟨(2548,2568),[15]⟩,
  ⟨(2562,2564),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R54
