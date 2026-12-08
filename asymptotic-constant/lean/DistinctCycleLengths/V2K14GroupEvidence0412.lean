module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R412
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 284), (304, 304), (296, 296), (325, 324), (285, 284), (339, 336), (364, 368), (308, 304), (273, 272), (252, 248), (306, 304), (360, 364)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1178),[1]⟩,
  ⟨(1184,1191),[3]⟩,
  ⟨(1192,1197),[26]⟩,
  ⟨(1243,1244),[8]⟩,
  ⟨(1456,1464),[18]⟩,
  ⟨(1541,1544),[7]⟩,
  ⟨(1552,1559),[14]⟩,
  ⟨(1552,1563),[16]⟩,
  ⟨(1580,1586),[25]⟩,
  ⟨(1588,1596),[0]⟩,
  ⟨(1620,1621),[6]⟩,
  ⟨(1630,1636),[2]⟩,
  ⟨(1752,1761),[5]⟩,
  ⟨(1851,1852),[10]⟩,
  ⟨(1880,1884),[22]⟩,
  ⟨(1892,1894),[19]⟩,
  ⟨(2052,2057),[27]⟩,
  ⟨(2064,2076),[20]⟩,
  ⟨(2092,2099),[28]⟩,
  ⟨(2136,2140),[11]⟩,
  ⟨(2136,2144),[12]⟩,
  ⟨(2148,2152),[23]⟩,
  ⟨(2152,2153),[9]⟩,
  ⟨(2187,2188),[4]⟩,
  ⟨(2428,2434),[13]⟩,
  ⟨(2448,2454),[24]⟩,
  ⟨(2500,2502),[21]⟩,
  ⟨(2580,2581),[15, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R412
