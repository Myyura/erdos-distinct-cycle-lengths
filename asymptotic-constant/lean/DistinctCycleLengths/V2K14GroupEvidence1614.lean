module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1614
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 297), (333, 329), (313, 309), (256, 255), (295, 293), (295, 292), (289, 290), (314, 311), (292, 291), (250, 251), (354, 351), (285, 285)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1181),[13]⟩,
  ⟨(1181,1191),[3]⟩,
  ⟨(1184,1190),[22]⟩,
  ⟨(1184,1194),[0]⟩,
  ⟨(1189,1194),[1]⟩,
  ⟨(1192,1204),[14]⟩,
  ⟨(1665,1667),[11]⟩,
  ⟨(1687,1695),[19]⟩,
  ⟨(1693,1701),[10]⟩,
  ⟨(1715,1729),[18]⟩,
  ⟨(1747,1759),[4]⟩,
  ⟨(1754,1766),[6]⟩,
  ⟨(1780,1787),[21]⟩,
  ⟨(1781,1791),[25]⟩,
  ⟨(1782,1796),[15]⟩,
  ⟨(1787,1798),[2]⟩,
  ⟨(1792,1805),[12]⟩,
  ⟨(1793,1806),[23]⟩,
  ⟨(1853,1870),[8]⟩,
  ⟨(1857,1872),[9]⟩,
  ⟨(1871,1886),[16]⟩,
  ⟨(1875,1888),[17]⟩,
  ⟨(2344,2358),[7]⟩,
  ⟨(2347,2359),[26]⟩,
  ⟨(2350,2363),[5]⟩,
  ⟨(2390,2407),[27]⟩,
  ⟨(2391,2410),[24]⟩,
  ⟨(2394,2411),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1614
