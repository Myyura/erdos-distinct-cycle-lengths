module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R609
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(355, 357), (296, 298), (297, 295), (265, 264), (304, 303), (329, 330), (280, 279), (312, 311), (304, 306), (328, 330), (284, 283), (275, 275)]
def word : Nat → Nat := fun i => (masks0_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1148),[0]⟩,
  ⟨(1199,1201),[1]⟩,
  ⟨(1208,1209),[19]⟩,
  ⟨(1225,1226),[22]⟩,
  ⟨(1431,1432),[10]⟩,
  ⟨(1496,1497),[6]⟩,
  ⟨(1503,1505),[28]⟩,
  ⟨(1534,1536),[5]⟩,
  ⟨(1535,1536),[8]⟩,
  ⟨(1539,1543),[7]⟩,
  ⟨(1573,1579),[3]⟩,
  ⟨(1596,1599),[15]⟩,
  ⟨(1755,1756),[2]⟩,
  ⟨(1810,1812),[11]⟩,
  ⟨(1813,1815),[23]⟩,
  ⟨(1879,1880),[20]⟩,
  ⟨(2028,2030),[9]⟩,
  ⟨(2045,2049),[18]⟩,
  ⟨(2084,2087),[17]⟩,
  ⟨(2101,2102),[27]⟩,
  ⟨(2129,2130),[4]⟩,
  ⟨(2136,2138),[26]⟩,
  ⟨(2140,2145),[25]⟩,
  ⟨(2150,2152),[16]⟩,
  ⟨(2398,2401),[12]⟩,
  ⟨(2420,2424),[24]⟩,
  ⟨(2434,2436),[21]⟩,
  ⟨(2475,2482),[14]⟩,
  ⟨(2481,2483),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R609
