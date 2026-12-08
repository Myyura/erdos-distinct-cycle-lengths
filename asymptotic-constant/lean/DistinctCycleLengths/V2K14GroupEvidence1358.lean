module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1358
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(332, 330), (278, 279), (332, 334), (334, 331), (302, 299), (294, 291), (352, 352), (272, 272), (274, 273), (324, 320), (312, 308), (308, 310)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1213,1218),[8]⟩,
  ⟨(1216,1224),[1]⟩,
  ⟨(1217,1222),[26]⟩,
  ⟨(1224,1228),[3]⟩,
  ⟨(1454,1460),[25]⟩,
  ⟨(1501,1514),[16]⟩,
  ⟨(1503,1510),[14]⟩,
  ⟨(1581,1590),[6]⟩,
  ⟨(1582,1583),[2]⟩,
  ⟨(1587,1594),[18]⟩,
  ⟨(1620,1624),[7]⟩,
  ⟨(1625,1626),[0]⟩,
  ⟨(1801,1802),[22]⟩,
  ⟨(1831,1838),[10]⟩,
  ⟨(1882,1896),[5]⟩,
  ⟨(1884,1892),[19]⟩,
  ⟨(2054,2060),[23]⟩,
  ⟨(2096,2100),[28]⟩,
  ⟨(2138,2144),[27]⟩,
  ⟨(2143,2154),[20]⟩,
  ⟨(2174,2192),[12]⟩,
  ⟨(2176,2184),[9]⟩,
  ⟨(2176,2188),[11]⟩,
  ⟨(2181,2190),[4]⟩,
  ⟨(2459,2470),[24]⟩,
  ⟨(2468,2472),[15]⟩,
  ⟨(2497,2510),[13]⟩,
  ⟨(2502,2512),[21]⟩,
  ⟨(2528,2536),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1358
