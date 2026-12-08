module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R756
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (273, 272), (299, 297), (288, 287), (296, 297), (327, 330), (305, 307), (351, 350), (266, 268), (292, 293), (329, 331), (321, 321)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1173),[8]⟩,
  ⟨(1191,1192),[3]⟩,
  ⟨(1210,1213),[1]⟩,
  ⟨(1214,1218),[26]⟩,
  ⟨(1470,1472),[7]⟩,
  ⟨(1527,1528),[2]⟩,
  ⟨(1533,1535),[0]⟩,
  ⟨(1540,1542),[18]⟩,
  ⟨(1551,1552),[14]⟩,
  ⟨(1574,1582),[6]⟩,
  ⟨(1591,1595),[16]⟩,
  ⟨(1594,1600),[25]⟩,
  ⟨(1789,1792),[10]⟩,
  ⟨(1821,1824),[22]⟩,
  ⟨(1853,1855),[19]⟩,
  ⟨(1855,1861),[5]⟩,
  ⟨(2056,2059),[9]⟩,
  ⟨(2063,2070),[11]⟩,
  ⟨(2103,2113),[12]⟩,
  ⟨(2126,2133),[4]⟩,
  ⟨(2127,2128),[20]⟩,
  ⟨(2131,2132),[28]⟩,
  ⟨(2137,2139),[27]⟩,
  ⟨(2146,2151),[23]⟩,
  ⟨(2434,2440),[13]⟩,
  ⟨(2460,2461),[15]⟩,
  ⟨(2471,2474),[21]⟩,
  ⟨(2485,2493),[24]⟩,
  ⟨(2532,2536),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R756
