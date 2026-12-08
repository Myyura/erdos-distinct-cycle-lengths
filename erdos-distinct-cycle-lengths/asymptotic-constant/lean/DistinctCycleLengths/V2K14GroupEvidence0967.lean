module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R967
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 284), (273, 277), (273, 277), (308, 303), (273, 277), (290, 284), (273, 277), (290, 284), (273, 277), (273, 277), (276, 282), (273, 277), (273, 277), (290, 284), (290, 284)]
def word : Nat → Nat := fun i => (masks0_142[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1120),[46]⟩,
  ⟨(1122,1126),[0, 2, 35]⟩,
  ⟨(1141,1144),[7]⟩,
  ⟨(1382,1392),[3]⟩,
  ⟨(1420,1423),[14]⟩,
  ⟨(1658,1674),[45]⟩,
  ⟨(1672,1676),[1]⟩,
  ⟨(1688,1692),[27]⟩,
  ⟨(1690,1695),[8]⟩,
  ⟨(1709,1724),[28]⟩,
  ⟨(1928,1946),[36]⟩,
  ⟨(1948,1958),[21, 22, 23, 40, 41, 42]⟩,
  ⟨(1960,1962),[4, 5, 6]⟩,
  ⟨(1966,1977),[47]⟩,
  ⟨(1979,1980),[10, 11, 12, 31, 32, 33]⟩,
  ⟨(1991,2000),[15, 16, 17]⟩,
  ⟨(2204,2228),[44]⟩,
  ⟨(2236,2249),[9]⟩,
  ⟨(2238,2242),[26]⟩,
  ⟨(2263,2270),[29]⟩,
  ⟨(2275,2290),[19]⟩,
  ⟨(2508,2514),[37, 38, 39]⟩,
  ⟨(2526,2528),[24, 43]⟩,
  ⟨(2545,2546),[48, 49, 50]⟩,
  ⟨(2547,2560),[13, 34]⟩,
  ⟨(2768,2801),[51]⟩,
  ⟨(2784,2796),[25]⟩,
  ⟨(2816,2817),[30]⟩,
  ⟨(2829,2836),[18, 20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R967
