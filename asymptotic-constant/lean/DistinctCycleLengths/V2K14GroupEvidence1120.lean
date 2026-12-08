module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1120
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 269), (290, 294), (265, 269), (342, 323), (290, 294), (330, 311), (273, 278), (289, 293), (267, 271), (265, 269), (290, 294), (290, 294), (283, 276), (277, 281), (265, 269)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1126),[48]⟩,
  ⟨(1122,1138),[1]⟩,
  ⟨(1135,1141),[11]⟩,
  ⟨(1137,1155),[3]⟩,
  ⟨(1157,1164),[16]⟩,
  ⟨(1421,1423),[0]⟩,
  ⟨(1450,1453),[26]⟩,
  ⟨(1665,1679),[45]⟩,
  ⟨(1694,1695),[36]⟩,
  ⟨(1724,1726),[7]⟩,
  ⟨(1732,1733),[14]⟩,
  ⟨(1737,1747),[5]⟩,
  ⟨(1915,1944),[15, 33]⟩,
  ⟨(1924,1941),[29]⟩,
  ⟨(1927,1956),[17, 35]⟩,
  ⟨(1936,1953),[31]⟩,
  ⟨(1965,1971),[2]⟩,
  ⟨(1995,2000),[27]⟩,
  ⟨(2003,2009),[47]⟩,
  ⟨(2005,2010),[19, 37]⟩,
  ⟨(2006,2012),[12, 44]⟩,
  ⟨(2020,2048),[4]⟩,
  ⟨(2032,2060),[6]⟩,
  ⟨(2033,2038),[22]⟩,
  ⟨(2053,2071),[8, 40]⟩,
  ⟨(2065,2083),[10, 42]⟩,
  ⟨(2248,2249),[32]⟩,
  ⟨(2254,2264),[41]⟩,
  ⟨(2262,2271),[34]⟩,
  ⟨(2316,2326),[9]⟩,
  ⟨(2332,2357),[18]⟩,
  ⟨(2504,2529),[24]⟩,
  ⟨(2516,2541),[25]⟩,
  ⟨(2545,2559),[49]⟩,
  ⟨(2552,2555),[20, 39]⟩,
  ⟨(2554,2556),[13, 46]⟩,
  ⟨(2575,2588),[23]⟩,
  ⟨(2608,2628),[50]⟩,
  ⟨(2620,2640),[51]⟩,
  ⟨(2817,2824),[30]⟩,
  ⟨(2833,2838),[28]⟩,
  ⟨(2846,2864),[43]⟩,
  ⟨(2870,2887),[38]⟩,
  ⟨(2921,2926),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1120
