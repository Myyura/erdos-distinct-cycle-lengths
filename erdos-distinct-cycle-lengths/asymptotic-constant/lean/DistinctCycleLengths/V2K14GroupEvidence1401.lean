module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1401
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 285), (282, 282), (286, 293), (286, 290), (295, 282), (282, 284), (265, 259), (280, 281), (298, 299), (289, 284), (282, 288), (299, 296)]
def word : Nat → Nat := fun i => (masks0_96[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1126),[14]⟩,
  ⟨(1137,1143),[1]⟩,
  ⟨(1138,1151),[12]⟩,
  ⟨(1139,1143),[3]⟩,
  ⟨(1142,1152),[23]⟩,
  ⟨(1155,1164),[0]⟩,
  ⟨(1679,1685),[16]⟩,
  ⟨(1692,1697),[20]⟩,
  ⟨(1694,1699),[17]⟩,
  ⟨(1696,1709),[15]⟩,
  ⟨(1697,1699),[7]⟩,
  ⟨(1702,1708),[9]⟩,
  ⟨(1708,1710),[11]⟩,
  ⟨(1712,1713),[8]⟩,
  ⟨(1713,1721),[21]⟩,
  ⟨(1716,1718),[5]⟩,
  ⟨(1717,1727),[26]⟩,
  ⟨(1721,1722),[4]⟩,
  ⟨(1724,1732),[24]⟩,
  ⟨(1724,1733),[6]⟩,
  ⟨(1730,1731),[2]⟩,
  ⟨(1732,1747),[25]⟩,
  ⟨(2253,2276),[18]⟩,
  ⟨(2254,2264),[19]⟩,
  ⟨(2277,2283),[13]⟩,
  ⟨(2286,2291),[10]⟩,
  ⟨(2300,2305),[27]⟩,
  ⟨(2307,2308),[22]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1401
