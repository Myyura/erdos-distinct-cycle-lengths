module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R527
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(255, 251), (268, 268), (326, 325), (290, 288), (319, 316), (353, 357), (352, 355), (216, 213), (278, 276), (330, 329), (252, 253), (342, 341)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1151,1152),[20]⟩,
  ⟨(1164,1172),[3]⟩,
  ⟨(1185,1188),[22]⟩,
  ⟨(1205,1213),[0]⟩,
  ⟨(1212,1213),[1]⟩,
  ⟨(1225,1226),[7]⟩,
  ⟨(1634,1646),[23]⟩,
  ⟨(1658,1663),[16]⟩,
  ⟨(1664,1670),[26]⟩,
  ⟨(1687,1697),[24]⟩,
  ⟨(1708,1717),[21]⟩,
  ⟨(1732,1734),[14]⟩,
  ⟨(1744,1747),[5]⟩,
  ⟨(1781,1786),[8]⟩,
  ⟨(1841,1846),[2]⟩,
  ⟨(1854,1861),[10]⟩,
  ⟨(1857,1859),[15]⟩,
  ⟨(1858,1860),[18]⟩,
  ⟨(1867,1875),[4]⟩,
  ⟨(1870,1871),[6]⟩,
  ⟨(1907,1911),[13]⟩,
  ⟨(1907,1912),[11]⟩,
  ⟨(2219,2231),[27]⟩,
  ⟨(2361,2366),[17]⟩,
  ⟨(2370,2379),[25]⟩,
  ⟨(2417,2419),[9]⟩,
  ⟨(2434,2436),[12]⟩,
  ⟨(2487,2493),[19]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R527
