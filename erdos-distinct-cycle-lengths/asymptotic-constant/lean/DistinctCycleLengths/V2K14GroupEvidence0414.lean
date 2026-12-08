module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R414
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 304), (320, 320), (318, 320), (325, 328), (241, 244), (291, 288), (308, 312), (307, 308), (335, 336), (253, 256), (314, 312), (302, 304)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1181),[1]⟩,
  ⟨(1182,1184),[3]⟩,
  ⟨(1203,1212),[8, 26]⟩,
  ⟨(1468,1472),[6]⟩,
  ⟨(1475,1484),[0]⟩,
  ⟨(1478,1480),[16]⟩,
  ⟨(1509,1516),[18]⟩,
  ⟨(1548,1549),[14, 25]⟩,
  ⟨(1562,1568),[2]⟩,
  ⟨(1592,1600),[7]⟩,
  ⟨(1723,1724),[5]⟩,
  ⟨(1736,1752),[19]⟩,
  ⟨(1879,1884),[22]⟩,
  ⟨(1902,1904),[10]⟩,
  ⟨(2021,2028),[4]⟩,
  ⟨(2062,2072),[27]⟩,
  ⟨(2067,2076),[12]⟩,
  ⟨(2078,2088),[20]⟩,
  ⟨(2102,2104),[23]⟩,
  ⟨(2138,2144),[11]⟩,
  ⟨(2149,2156),[28]⟩,
  ⟨(2161,2172),[9]⟩,
  ⟨(2412,2424),[15]⟩,
  ⟨(2420,2424),[24]⟩,
  ⟨(2435,2444),[21]⟩,
  ⟨(2444,2448),[13]⟩,
  ⟨(2471,2476),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R414
