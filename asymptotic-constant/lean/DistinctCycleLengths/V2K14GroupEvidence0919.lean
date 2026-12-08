module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R919
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 290), (276, 277), (300, 301), (276, 277), (300, 301), (303, 302), (300, 301), (300, 301), (291, 291), (276, 277), (272, 271), (276, 277), (276, 277), (308, 308), (276, 277)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1156),[3, 6]⟩,
  ⟨(1161,1163),[12]⟩,
  ⟨(1170,1171),[0]⟩,
  ⟨(1175,1177),[28]⟩,
  ⟨(1408,1410),[25]⟩,
  ⟨(1420,1423),[26]⟩,
  ⟨(1713,1717),[15, 18]⟩,
  ⟨(1722,1725),[7]⟩,
  ⟨(1727,1731),[32]⟩,
  ⟨(1763,1766),[29]⟩,
  ⟨(1967,1971),[47, 50]⟩,
  ⟨(1984,1990),[27, 35]⟩,
  ⟨(2003,2006),[40, 42, 46, 49]⟩,
  ⟨(2008,2012),[17, 21]⟩,
  ⟨(2020,2025),[30, 34]⟩,
  ⟨(2025,2031),[2, 5, 9, 11]⟩,
  ⟨(2026,2027),[16, 24]⟩,
  ⟨(2043,2046),[1, 4]⟩,
  ⟨(2265,2271),[22]⟩,
  ⟨(2283,2286),[19]⟩,
  ⟨(2288,2292),[44]⟩,
  ⟨(2315,2320),[33, 36]⟩,
  ⟨(2567,2573),[41, 43]⟩,
  ⟨(2584,2592),[31, 38]⟩,
  ⟨(2608,2614),[14]⟩,
  ⟨(2620,2627),[37]⟩,
  ⟨(2626,2629),[13, 20]⟩,
  ⟨(2643,2648),[8, 10]⟩,
  ⟨(2835,2840),[23]⟩,
  ⟨(2840,2846),[51]⟩,
  ⟨(2867,2874),[39]⟩,
  ⟨(2876,2881),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R919
