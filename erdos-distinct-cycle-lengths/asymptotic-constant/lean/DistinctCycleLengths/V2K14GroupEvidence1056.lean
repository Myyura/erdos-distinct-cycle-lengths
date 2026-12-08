module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1056
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 286), (392, 338), (258, 302), (251, 248), (274, 309), (283, 324), (308, 303), (294, 293), (328, 371), (261, 199), (269, 274), (334, 283)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1217),[26]⟩,
  ⟨(1146,1224),[1]⟩,
  ⟨(1154,1194),[16]⟩,
  ⟨(1161,1231),[7]⟩,
  ⟨(1163,1194),[3]⟩,
  ⟨(1178,1180),[0]⟩,
  ⟨(1631,1684),[17]⟩,
  ⟨(1633,1634),[5]⟩,
  ⟨(1635,1722),[18]⟩,
  ⟨(1637,1672),[6]⟩,
  ⟨(1699,1819),[23]⟩,
  ⟨(1709,1782),[19]⟩,
  ⟨(1727,1760),[25]⟩,
  ⟨(1739,1856),[4]⟩,
  ⟨(1754,1778),[2]⟩,
  ⟨(1754,1783),[13]⟩,
  ⟨(1791,1793),[8]⟩,
  ⟨(1792,1840),[14]⟩,
  ⟨(1871,1889),[10]⟩,
  ⟨(1881,1883),[9]⟩,
  ⟨(1883,1921),[21]⟩,
  ⟨(1889,1911),[22]⟩,
  ⟨(2285,2444),[20]⟩,
  ⟨(2293,2368),[12]⟩,
  ⟨(2327,2334),[27]⟩,
  ⟨(2329,2381),[24]⟩,
  ⟨(2352,2469),[11]⟩,
  ⟨(2394,2400),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1056
