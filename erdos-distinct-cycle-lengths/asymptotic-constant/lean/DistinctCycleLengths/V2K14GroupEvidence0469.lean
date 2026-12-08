module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R469
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (312, 315), (280, 277), (288, 289), (304, 308), (368, 365), (320, 320), (320, 326), (272, 266), (272, 269), (304, 301), (352, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1181,1184),[26]⟩,
  ⟨(1200,1204),[1]⟩,
  ⟨(1212,1216),[8]⟩,
  ⟨(1226,1232),[3]⟩,
  ⟨(1432,1440),[7]⟩,
  ⟨(1440,1441),[18]⟩,
  ⟨(1534,1536),[0]⟩,
  ⟨(1562,1568),[2]⟩,
  ⟨(1568,1575),[14]⟩,
  ⟨(1584,1589),[16]⟩,
  ⟨(1604,1616),[6]⟩,
  ⟨(1607,1616),[25]⟩,
  ⟨(1800,1808),[5, 10]⟩,
  ⟨(1856,1861),[19]⟩,
  ⟨(1869,1872),[22]⟩,
  ⟨(2075,2080),[27]⟩,
  ⟨(2076,2080),[9]⟩,
  ⟨(2080,2085),[20]⟩,
  ⟨(2103,2112),[28]⟩,
  ⟨(2104,2112),[11]⟩,
  ⟨(2118,2128),[12]⟩,
  ⟨(2206,2208),[4]⟩,
  ⟨(2208,2209),[23]⟩,
  ⟨(2396,2416),[13]⟩,
  ⟨(2443,2448),[24]⟩,
  ⟨(2448,2449),[21]⟩,
  ⟨(2507,2512),[17]⟩,
  ⟨(2544,2549),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R469
