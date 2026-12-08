module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R846
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (311, 309), (300, 301), (340, 341), (296, 297), (308, 309), (275, 273), (313, 315), (311, 309), (307, 305), (279, 278), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1202),[0]⟩,
  ⟨(1206,1207),[22]⟩,
  ⟨(1224,1226),[3]⟩,
  ⟨(1225,1226),[9]⟩,
  ⟨(1421,1425),[2]⟩,
  ⟨(1425,1429),[6]⟩,
  ⟨(1467,1470),[28]⟩,
  ⟨(1501,1505),[1]⟩,
  ⟨(1516,1518),[19]⟩,
  ⟨(1576,1581),[7]⟩,
  ⟨(1604,1606),[18]⟩,
  ⟨(1616,1618),[14]⟩,
  ⟨(1811,1813),[16]⟩,
  ⟨(1812,1817),[25]⟩,
  ⟨(1824,1826),[4]⟩,
  ⟨(1833,1834),[10]⟩,
  ⟨(2081,2082),[24]⟩,
  ⟨(2090,2093),[8]⟩,
  ⟨(2094,2097),[12]⟩,
  ⟨(2107,2109),[5]⟩,
  ⟨(2128,2132),[15]⟩,
  ⟨(2149,2150),[27]⟩,
  ⟨(2161,2162),[23]⟩,
  ⟨(2182,2185),[11]⟩,
  ⟨(2412,2417),[26]⟩,
  ⟨(2419,2421),[17, 20]⟩,
  ⟨(2425,2429),[21]⟩,
  ⟨(2455,2460),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R846
