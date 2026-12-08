module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R572
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (303, 300), (308, 311), (348, 351), (304, 307), (313, 315), (267, 264), (323, 327), (301, 297), (299, 296), (277, 276), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1203,1204),[22]⟩,
  ⟨(1216,1222),[0]⟩,
  ⟨(1222,1223),[3]⟩,
  ⟨(1230,1231),[9]⟩,
  ⟨(1411,1415),[2]⟩,
  ⟨(1411,1416),[6]⟩,
  ⟨(1456,1460),[28]⟩,
  ⟨(1491,1495),[1]⟩,
  ⟨(1534,1541),[19]⟩,
  ⟨(1556,1563),[7]⟩,
  ⟨(1622,1629),[18]⟩,
  ⟨(1631,1637),[14]⟩,
  ⟨(1795,1801),[25]⟩,
  ⟨(1822,1823),[4]⟩,
  ⟨(1832,1840),[16]⟩,
  ⟨(1838,1839),[10]⟩,
  ⟨(2085,2086),[24]⟩,
  ⟨(2090,2091),[8]⟩,
  ⟨(2090,2092),[12]⟩,
  ⟨(2112,2113),[5]⟩,
  ⟨(2156,2158),[27]⟩,
  ⟨(2159,2171),[15]⟩,
  ⟨(2165,2166),[23]⟩,
  ⟨(2178,2180),[11]⟩,
  ⟨(2395,2401),[26]⟩,
  ⟨(2418,2421),[21]⟩,
  ⟨(2429,2432),[20]⟩,
  ⟨(2439,2445),[13]⟩,
  ⟨(2440,2448),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R572
