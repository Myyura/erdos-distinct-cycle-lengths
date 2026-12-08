module
public import Mathlib.Tactic.Eval
public import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingHistogram13
public import DistinctCycleLengths.V2K14MovingHistogram13

/-! The interpreter proposes compact integers. The kernel checks each one. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check13

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def p0 := ((packets block13).drop 0).take 48
def v0 : Nat × Nat := eval% packetSum p0
theorem c0 : packetSum p0 = v0 := by decide +kernel

def p1 := ((packets block13).drop 48).take 48
def v1 : Nat × Nat := eval% packetSum p1
theorem c1 : packetSum p1 = v1 := by decide +kernel

def p2 := ((packets block13).drop 96).take 48
def v2 : Nat × Nat := eval% packetSum p2
theorem c2 : packetSum p2 = v2 := by decide +kernel

def p3 := ((packets block13).drop 144).take 48
def v3 : Nat × Nat := eval% packetSum p3
theorem c3 : packetSum p3 = v3 := by decide +kernel

def p4 := ((packets block13).drop 192).take 48
def v4 : Nat × Nat := eval% packetSum p4
theorem c4 : packetSum p4 = v4 := by decide +kernel

def p5 := ((packets block13).drop 240).take 48
def v5 : Nat × Nat := eval% packetSum p5
theorem c5 : packetSum p5 = v5 := by decide +kernel

def p6 := ((packets block13).drop 288).take 48
def v6 : Nat × Nat := eval% packetSum p6
theorem c6 : packetSum p6 = v6 := by decide +kernel

def p7 := ((packets block13).drop 336).take 48
def v7 : Nat × Nat := eval% packetSum p7
theorem c7 : packetSum p7 = v7 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check13
