module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R754
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (307, 307), (303, 304), (343, 344), (299, 300), (310, 311), (271, 271), (317, 318), (306, 306), (303, 303), (278, 278), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1206),[22]⟩,
  ⟨(1206,1208),[0]⟩,
  ⟨(1223,1225),[3]⟩,
  ⟨(1226,1228),[9]⟩,
  ⟨(1419,1420),[2]⟩,
  ⟨(1422,1423),[6]⟩,
  ⟨(1464,1465),[28]⟩,
  ⟨(1499,1500),[1]⟩,
  ⟨(1522,1525),[19]⟩,
  ⟨(1571,1572),[7]⟩,
  ⟨(1610,1613),[18]⟩,
  ⟨(1621,1624),[14]⟩,
  ⟨(1807,1809),[25]⟩,
  ⟨(1818,1822),[16]⟩,
  ⟨(1823,1825),[4]⟩,
  ⟨(1834,1836),[10]⟩,
  ⟨(2081,2084),[24]⟩,
  ⟨(2089,2092),[8]⟩,
  ⟨(2092,2095),[12]⟩,
  ⟨(2108,2111),[5]⟩,
  ⟨(2139,2144),[15]⟩,
  ⟨(2150,2153),[27]⟩,
  ⟨(2161,2164),[23]⟩,
  ⟨(2180,2183),[11]⟩,
  ⟨(2407,2409),[26]⟩,
  ⟨(2421,2425),[20]⟩,
  ⟨(2423,2425),[21]⟩,
  ⟨(2426,2430),[17]⟩,
  ⟨(2451,2453),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R754
