module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R565
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 304), (302, 304), (301, 302), (303, 304), (303, 305), (303, 304), (302, 303), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (301, 302), (303, 304), (303, 304)]
def word : Nat → Nat := fun i => (masks0_116[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1511,1517),[3, 7]⟩,
  ⟨(1512,1517),[35]⟩,
  ⟨(1512,1518),[29]⟩,
  ⟨(1513,1518),[1, 13]⟩,
  ⟨(1513,1519),[0, 12]⟩,
  ⟨(1514,1519),[24]⟩,
  ⟨(1514,1521),[15]⟩,
  ⟨(1515,1520),[44]⟩,
  ⟨(1515,1521),[45]⟩,
  ⟨(1812,1819),[5]⟩,
  ⟨(1814,1820),[11]⟩,
  ⟨(1815,1822),[16, 19]⟩,
  ⟨(1816,1822),[56]⟩,
  ⟨(1816,1823),[43]⟩,
  ⟨(1816,1824),[8]⟩,
  ⟨(1817,1823),[36]⟩,
  ⟨(1817,1824),[31]⟩,
  ⟨(1818,1825),[2]⟩,
  ⟨(2418,2428),[4]⟩,
  ⟨(2419,2427),[33]⟩,
  ⟨(2419,2428),[41]⟩,
  ⟨(2420,2429),[14, 51]⟩,
  ⟨(2420,2430),[48]⟩,
  ⟨(2421,2429),[22]⟩,
  ⟨(2421,2430),[23, 27]⟩,
  ⟨(2421,2431),[17]⟩,
  ⟨(2422,2430),[46]⟩,
  ⟨(2422,2431),[9, 53]⟩,
  ⟨(2423,2432),[39]⟩,
  ⟨(2423,2433),[30]⟩,
  ⟨(2721,2731),[49]⟩,
  ⟨(2721,2732),[47]⟩,
  ⟨(2722,2731),[20]⟩,
  ⟨(2722,2732),[21, 28]⟩,
  ⟨(2722,2733),[26]⟩,
  ⟨(2723,2732),[54]⟩,
  ⟨(2723,2733),[55]⟩,
  ⟨(2723,2734),[6, 10]⟩,
  ⟨(2724,2733),[38]⟩,
  ⟨(2724,2734),[34, 37, 40]⟩,
  ⟨(2724,2735),[32, 42]⟩,
  ⟨(2725,2735),[52]⟩,
  ⟨(2725,2736),[50]⟩,
  ⟨(2726,2736),[18, 25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R565
