module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1324
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (301, 290), (320, 320), (295, 295), (300, 301), (314, 315), (328, 329), (310, 311), (270, 270), (291, 291), (313, 314), (354, 354)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1201),[26]⟩,
  ⟨(1209,1218),[1]⟩,
  ⟨(1216,1226),[3]⟩,
  ⟨(1219,1220),[8]⟩,
  ⟨(1515,1524),[14]⟩,
  ⟨(1517,1518),[7]⟩,
  ⟨(1520,1521),[18]⟩,
  ⟨(1532,1536),[16]⟩,
  ⟨(1561,1564),[25]⟩,
  ⟨(1600,1603),[6]⟩,
  ⟨(1606,1608),[0]⟩,
  ⟨(1607,1616),[2]⟩,
  ⟨(1827,1837),[10]⟩,
  ⟨(1835,1843),[22]⟩,
  ⟨(1842,1845),[5]⟩,
  ⟨(1878,1881),[19]⟩,
  ⟨(2094,2103),[11]⟩,
  ⟨(2111,2115),[12]⟩,
  ⟨(2119,2127),[9]⟩,
  ⟨(2122,2130),[20]⟩,
  ⟨(2145,2153),[23]⟩,
  ⟨(2149,2151),[27]⟩,
  ⟨(2150,2159),[28]⟩,
  ⟨(2184,2192),[4]⟩,
  ⟨(2459,2464),[24]⟩,
  ⟨(2461,2463),[13]⟩,
  ⟨(2488,2496),[21]⟩,
  ⟨(2515,2522),[15]⟩,
  ⟨(2538,2542),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1324
