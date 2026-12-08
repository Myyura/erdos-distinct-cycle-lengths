module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R446
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 310), (349, 348), (312, 312), (256, 256), (313, 312), (286, 282), (306, 310), (302, 306), (334, 335), (255, 258), (284, 281), (293, 295)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1179),[16]⟩,
  ⟨(1184,1194),[26]⟩,
  ⟨(1195,1196),[1]⟩,
  ⟨(1200,1202),[3]⟩,
  ⟨(1209,1213),[7]⟩,
  ⟨(1225,1229),[0]⟩,
  ⟨(1684,1687),[6]⟩,
  ⟨(1699,1700),[5]⟩,
  ⟨(1725,1737),[18]⟩,
  ⟨(1738,1752),[17]⟩,
  ⟨(1758,1761),[13]⟩,
  ⟨(1772,1775),[23]⟩,
  ⟨(1803,1805),[4]⟩,
  ⟨(1804,1807),[2]⟩,
  ⟨(1806,1812),[14]⟩,
  ⟨(1808,1815),[19]⟩,
  ⟨(1808,1818),[8]⟩,
  ⟨(1823,1833),[25]⟩,
  ⟨(1876,1878),[22]⟩,
  ⟨(1878,1881),[10]⟩,
  ⟨(1891,1893),[21]⟩,
  ⟨(1893,1896),[9]⟩,
  ⟨(2374,2377),[24]⟩,
  ⟨(2386,2394),[11]⟩,
  ⟨(2397,2400),[12]⟩,
  ⟨(2405,2408),[27]⟩,
  ⟨(2409,2420),[20]⟩,
  ⟨(2417,2421),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R446
