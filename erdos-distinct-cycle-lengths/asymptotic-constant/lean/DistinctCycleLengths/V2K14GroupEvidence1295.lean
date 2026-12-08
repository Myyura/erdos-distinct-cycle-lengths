module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1295
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 294), (289, 291), (286, 285), (338, 337), (261, 262), (321, 323), (292, 293), (313, 314), (289, 291), (324, 324), (262, 262), (269, 269)]
def word : Nat → Nat := fun i => (masks0_91[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1153,1154),[1]⟩,
  ⟨(1163,1167),[22]⟩,
  ⟨(1168,1171),[3]⟩,
  ⟨(1176,1178),[6]⟩,
  ⟨(1185,1190),[7]⟩,
  ⟨(1230,1231),[14]⟩,
  ⟨(1661,1663),[9]⟩,
  ⟨(1696,1701),[2]⟩,
  ⟨(1708,1710),[16]⟩,
  ⟨(1719,1722),[13]⟩,
  ⟨(1732,1735),[24]⟩,
  ⟨(1766,1769),[20]⟩,
  ⟨(1768,1769),[8]⟩,
  ⟨(1770,1775),[15]⟩,
  ⟨(1775,1779),[10]⟩,
  ⟨(1799,1801),[5]⟩,
  ⟨(1801,1807),[26]⟩,
  ⟨(1803,1807),[0]⟩,
  ⟨(1805,1808),[4]⟩,
  ⟨(1811,1813),[18]⟩,
  ⟨(1844,1850),[21]⟩,
  ⟨(1846,1851),[25]⟩,
  ⟨(2321,2330),[23]⟩,
  ⟨(2339,2343),[17]⟩,
  ⟨(2348,2352),[11]⟩,
  ⟨(2360,2364),[19]⟩,
  ⟨(2378,2382),[27]⟩,
  ⟨(2406,2409),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1295
