module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R706
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 336), (299, 302), (306, 308), (315, 316), (258, 258), (324, 322), (220, 221), (338, 337), (361, 358), (265, 266), (258, 256), (262, 262)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[16]⟩,
  ⟨(1153,1154),[7]⟩,
  ⟨(1164,1165),[0]⟩,
  ⟨(1194,1198),[3]⟩,
  ⟨(1210,1211),[1]⟩,
  ⟨(1223,1226),[26]⟩,
  ⟨(1658,1660),[18]⟩,
  ⟨(1680,1682),[6]⟩,
  ⟨(1685,1690),[13]⟩,
  ⟨(1686,1690),[19]⟩,
  ⟨(1698,1702),[2]⟩,
  ⟨(1706,1707),[10]⟩,
  ⟨(1731,1735),[9]⟩,
  ⟨(1746,1747),[4]⟩,
  ⟨(1783,1784),[17]⟩,
  ⟨(1801,1803),[8]⟩,
  ⟨(1804,1807),[5]⟩,
  ⟨(1834,1835),[14]⟩,
  ⟨(1847,1854),[23]⟩,
  ⟨(1863,1867),[25]⟩,
  ⟨(1889,1890),[22]⟩,
  ⟨(1913,1919),[21]⟩,
  ⟨(2238,2239),[20]⟩,
  ⟨(2322,2326),[15]⟩,
  ⟨(2325,2331),[12]⟩,
  ⟨(2383,2385),[11]⟩,
  ⟨(2400,2401),[27]⟩,
  ⟨(2495,2503),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R706
