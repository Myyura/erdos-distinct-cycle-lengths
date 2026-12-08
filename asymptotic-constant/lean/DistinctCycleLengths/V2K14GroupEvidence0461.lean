module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R461
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 283), (298, 299), (286, 287), (266, 266), (323, 323), (327, 327), (315, 315), (306, 307), (315, 315), (306, 307), (331, 331), (347, 348)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1217,1220),[3]⟩,
  ⟨(1234,1236),[1]⟩,
  ⟨(1242,1244),[26]⟩,
  ⟨(1251,1252),[8]⟩,
  ⟨(1446,1450),[18]⟩,
  ⟨(1464,1466),[7]⟩,
  ⟨(1479,1482),[14]⟩,
  ⟨(1553,1554),[16]⟩,
  ⟨(1553,1556),[0]⟩,
  ⟨(1577,1580),[2]⟩,
  ⟨(1626,1628),[6, 25]⟩,
  ⟨(1839,1842),[10]⟩,
  ⟨(1847,1850),[22]⟩,
  ⟨(1855,1858),[5]⟩,
  ⟨(1863,1866),[19]⟩,
  ⟨(2109,2112),[11]⟩,
  ⟨(2116,2120),[20]⟩,
  ⟨(2134,2136),[9]⟩,
  ⟨(2165,2170),[27]⟩,
  ⟨(2183,2184),[12]⟩,
  ⟨(2189,2194),[28]⟩,
  ⟨(2198,2202),[4, 23]⟩,
  ⟨(2451,2456),[21]⟩,
  ⟨(2460,2464),[13, 17]⟩,
  ⟨(2468,2472),[15]⟩,
  ⟨(2485,2488),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R461
