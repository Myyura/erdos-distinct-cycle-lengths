module
public import Mathlib.Tactic.Eval
public import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingHistogram17
public import DistinctCycleLengths.V2K14MovingHistogram17

/-! The interpreter proposes compact integers. The kernel checks each one. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check17

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def p0 := ((packets block17).drop 0).take 48
def v0 : Nat × Nat := eval% packetSum p0
theorem c0 : packetSum p0 = v0 := by decide +kernel

def p1 := ((packets block17).drop 48).take 48
def v1 : Nat × Nat := eval% packetSum p1
theorem c1 : packetSum p1 = v1 := by decide +kernel

def p2 := ((packets block17).drop 96).take 48
def v2 : Nat × Nat := eval% packetSum p2
theorem c2 : packetSum p2 = v2 := by decide +kernel

def p3 := ((packets block17).drop 144).take 48
def v3 : Nat × Nat := eval% packetSum p3
theorem c3 : packetSum p3 = v3 := by decide +kernel

def p4 := ((packets block17).drop 192).take 48
def v4 : Nat × Nat := eval% packetSum p4
theorem c4 : packetSum p4 = v4 := by decide +kernel

def p5 := ((packets block17).drop 240).take 48
def v5 : Nat × Nat := eval% packetSum p5
theorem c5 : packetSum p5 = v5 := by decide +kernel

def p6 := ((packets block17).drop 288).take 48
def v6 : Nat × Nat := eval% packetSum p6
theorem c6 : packetSum p6 = v6 := by decide +kernel

def p7 := ((packets block17).drop 336).take 48
def v7 : Nat × Nat := eval% packetSum p7
theorem c7 : packetSum p7 = v7 := by decide +kernel

def p8 := ((packets block17).drop 384).take 48
def v8 : Nat × Nat := eval% packetSum p8
theorem c8 : packetSum p8 = v8 := by decide +kernel

def p9 := ((packets block17).drop 432).take 48
def v9 : Nat × Nat := eval% packetSum p9
theorem c9 : packetSum p9 = v9 := by decide +kernel

def p10 := ((packets block17).drop 480).take 48
def v10 : Nat × Nat := eval% packetSum p10
theorem c10 : packetSum p10 = v10 := by decide +kernel

def p11 := ((packets block17).drop 528).take 48
def v11 : Nat × Nat := eval% packetSum p11
theorem c11 : packetSum p11 = v11 := by decide +kernel

def p12 := ((packets block17).drop 576).take 48
def v12 : Nat × Nat := eval% packetSum p12
theorem c12 : packetSum p12 = v12 := by decide +kernel

def p13 := ((packets block17).drop 624).take 48
def v13 : Nat × Nat := eval% packetSum p13
theorem c13 : packetSum p13 = v13 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check17
