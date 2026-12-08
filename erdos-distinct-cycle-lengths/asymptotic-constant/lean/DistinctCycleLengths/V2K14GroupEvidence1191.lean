module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1191
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(240, 239), (280, 284), (290, 294), (325, 325), (316, 344), (273, 273), (280, 260), (336, 331), (264, 278), (298, 297), (304, 308), (355, 326)]
def word : Nat → Nat := fun i => (masks0_90[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1142,1153),[22]⟩,
  ⟨(1147,1159),[1]⟩,
  ⟨(1179,1181),[14]⟩,
  ⟨(1201,1203),[0]⟩,
  ⟨(1209,1221),[13]⟩,
  ⟨(1219,1226),[3]⟩,
  ⟨(1659,1662),[6]⟩,
  ⟨(1671,1715),[10]⟩,
  ⟨(1703,1704),[8]⟩,
  ⟨(1712,1760),[12]⟩,
  ⟨(1741,1788),[4]⟩,
  ⟨(1750,1755),[18]⟩,
  ⟨(1752,1760),[11]⟩,
  ⟨(1754,1755),[23]⟩,
  ⟨(1768,1770),[16]⟩,
  ⟨(1768,1774),[2]⟩,
  ⟨(1792,1839),[19]⟩,
  ⟨(1795,1846),[21]⟩,
  ⟨(1812,1848),[25]⟩,
  ⟨(1841,1844),[9]⟩,
  ⟨(1902,1904),[15]⟩,
  ⟨(1907,1909),[17]⟩,
  ⟨(2312,2355),[5]⟩,
  ⟨(2337,2346),[20]⟩,
  ⟨(2363,2381),[26]⟩,
  ⟨(2370,2375),[24]⟩,
  ⟨(2383,2384),[7]⟩,
  ⟨(2413,2461),[27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1191
