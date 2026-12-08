module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1310
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 297), (308, 311), (308, 311), (308, 311), (308, 311), (308, 311), (308, 311), (304, 297), (308, 311), (304, 297), (317, 323), (314, 308)]
def word : Nat → Nat := fun i => (masks0_62[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1216,1224),[15, 26]⟩,
  ⟨(1227,1234),[0]⟩,
  ⟨(1239,1243),[6]⟩,
  ⟨(1536,1541),[3, 7, 22]⟩,
  ⟨(1545,1553),[1, 13, 17]⟩,
  ⟨(1546,1552),[8]⟩,
  ⟨(1555,1564),[2]⟩,
  ⟨(1838,1840),[11]⟩,
  ⟨(1849,1850),[5, 16]⟩,
  ⟨(1859,1861),[25]⟩,
  ⟨(2135,2144),[19]⟩,
  ⟨(2146,2154),[4, 20, 23]⟩,
  ⟨(2147,2153),[27]⟩,
  ⟨(2158,2163),[14, 18, 28]⟩,
  ⟨(2465,2472),[21, 24]⟩,
  ⟨(2466,2471),[12]⟩,
  ⟨(2473,2500),[9]⟩,
  ⟨(2475,2483),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1310
