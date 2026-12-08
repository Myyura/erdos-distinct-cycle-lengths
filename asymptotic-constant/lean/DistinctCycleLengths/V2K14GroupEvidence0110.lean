module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R110
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(168, 171), (136, 137), (172, 171), (160, 163), (144, 146), (144, 146), (172, 172), (132, 132), (136, 138), (160, 160), (160, 157), (156, 154)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1202),[8]⟩,
  ⟨(1200,1204),[26]⟩,
  ⟨(1216,1222),[1]⟩,
  ⟨(1224,1228),[3]⟩,
  ⟨(1454,1456),[25]⟩,
  ⟨(1480,1488),[16]⟩,
  ⟨(1480,1498),[14]⟩,
  ⟨(1578,1584),[6]⟩,
  ⟨(1582,1592),[2]⟩,
  ⟨(1584,1594),[18]⟩,
  ⟨(1616,1630),[7]⟩,
  ⟨(1624,1628),[0]⟩,
  ⟨(1784,1792),[22]⟩,
  ⟨(1832,1840),[10]⟩,
  ⟨(1848,1854),[19]⟩,
  ⟨(1896,1902),[5]⟩,
  ⟨(2032,2048),[23]⟩,
  ⟨(2098,2104),[28]⟩,
  ⟨(2128,2132),[20]⟩,
  ⟨(2136,2144),[27]⟩,
  ⟨(2152,2164),[12]⟩,
  ⟨(2152,2174),[11]⟩,
  ⟨(2160,2168),[9]⟩,
  ⟨(2160,2172),[4]⟩,
  ⟨(2432,2442),[15]⟩,
  ⟨(2456,2466),[24]⟩,
  ⟨(2488,2492),[21]⟩,
  ⟨(2512,2520),[13]⟩,
  ⟨(2528,2532),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R110
