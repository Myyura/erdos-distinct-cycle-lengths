module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1384
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 301), (326, 343), (302, 307), (246, 250), (294, 300), (300, 280), (278, 308), (352, 308), (322, 376), (278, 281), (248, 252), (282, 263)]
def word : Nat → Nat := fun i => (masks0_99[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1234),[7]⟩,
  ⟨(1146,1175),[3]⟩,
  ⟨(1171,1174),[0]⟩,
  ⟨(1176,1182),[1]⟩,
  ⟨(1177,1208),[18]⟩,
  ⟨(1199,1204),[24]⟩,
  ⟨(1626,1648),[6]⟩,
  ⟨(1670,1671),[5]⟩,
  ⟨(1681,1700),[17]⟩,
  ⟨(1708,1760),[13]⟩,
  ⟨(1722,1726),[16]⟩,
  ⟨(1726,1805),[8]⟩,
  ⟨(1728,1744),[4]⟩,
  ⟨(1739,1746),[2]⟩,
  ⟨(1784,1799),[19]⟩,
  ⟨(1788,1878),[11]⟩,
  ⟨(1790,1798),[14]⟩,
  ⟨(1792,1795),[25]⟩,
  ⟨(1794,1909),[10]⟩,
  ⟨(1814,1844),[23]⟩,
  ⟨(1877,1884),[22]⟩,
  ⟨(1890,1908),[21]⟩,
  ⟨(2298,2373),[9]⟩,
  ⟨(2318,2405),[12]⟩,
  ⟨(2354,2356),[20]⟩,
  ⟨(2359,2380),[15]⟩,
  ⟨(2366,2378),[26]⟩,
  ⟨(2368,2417),[27]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1384
