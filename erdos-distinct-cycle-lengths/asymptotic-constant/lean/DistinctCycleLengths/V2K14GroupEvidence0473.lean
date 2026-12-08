module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R473
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(334, 334), (248, 244), (318, 322), (244, 248), (280, 279), (277, 275), (333, 330), (267, 267), (337, 338), (297, 299), (271, 275), (295, 291)]
def word : Nat → Nat := fun i => (masks0_92[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1133),[1]⟩,
  ⟨(1132,1138),[0]⟩,
  ⟨(1163,1171),[14]⟩,
  ⟨(1182,1187),[12]⟩,
  ⟨(1187,1192),[19]⟩,
  ⟨(1194,1195),[7]⟩,
  ⟨(1628,1635),[16]⟩,
  ⟨(1634,1635),[17]⟩,
  ⟨(1659,1665),[15]⟩,
  ⟨(1702,1706),[5]⟩,
  ⟨(1720,1722),[26]⟩,
  ⟨(1730,1733),[3]⟩,
  ⟨(1737,1740),[18]⟩,
  ⟨(1766,1769),[13]⟩,
  ⟨(1767,1769),[8]⟩,
  ⟨(1769,1773),[10]⟩,
  ⟨(1774,1776),[23]⟩,
  ⟨(1775,1776),[2]⟩,
  ⟨(1776,1780),[24]⟩,
  ⟨(1821,1824),[4]⟩,
  ⟨(1861,1863),[11]⟩,
  ⟨(1869,1870),[21]⟩,
  ⟨(2268,2272),[25]⟩,
  ⟨(2286,2288),[6]⟩,
  ⟨(2293,2296),[27]⟩,
  ⟨(2358,2371),[22]⟩,
  ⟨(2377,2381),[20]⟩,
  ⟨(2409,2413),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R473
