module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R743
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 340), (296, 300), (304, 307), (284, 285), (252, 253), (328, 325), (355, 353), (340, 339), (273, 271), (264, 266), (324, 322), (351, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1160),[8]⟩,
  ⟨(1192,1198),[3]⟩,
  ⟨(1215,1216),[1]⟩,
  ⟨(1229,1232),[26]⟩,
  ⟨(1524,1528),[16]⟩,
  ⟨(1536,1537),[18]⟩,
  ⟨(1556,1560),[7]⟩,
  ⟨(1589,1592),[14]⟩,
  ⟨(1602,1606),[0]⟩,
  ⟨(1606,1616),[25]⟩,
  ⟨(1615,1622),[6]⟩,
  ⟨(1630,1631),[2]⟩,
  ⟨(1813,1816),[5]⟩,
  ⟨(1845,1846),[19]⟩,
  ⟨(1867,1872),[10]⟩,
  ⟨(1895,1896),[22]⟩,
  ⟨(2064,2072),[20]⟩,
  ⟨(2075,2080),[12]⟩,
  ⟨(2088,2091),[9]⟩,
  ⟨(2125,2128),[27]⟩,
  ⟨(2140,2144),[11]⟩,
  ⟨(2152,2154),[28]⟩,
  ⟨(2177,2184),[23]⟩,
  ⟨(2186,2190),[4]⟩,
  ⟨(2465,2472),[13]⟩,
  ⟨(2510,2511),[15]⟩,
  ⟨(2510,2520),[24]⟩,
  ⟨(2554,2558),[21]⟩,
  ⟨(2620,2630),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R743
