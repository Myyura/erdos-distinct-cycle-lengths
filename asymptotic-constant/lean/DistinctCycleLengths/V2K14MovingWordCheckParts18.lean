module
public import Mathlib.Tactic.Eval
public import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingHistogram18
public import DistinctCycleLengths.V2K14MovingHistogram18

/-! The interpreter proposes compact integers. The kernel checks each one. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check18

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def p0 := ((packets block18).drop 0).take 48
def v0 : Nat × Nat := eval% packetSum p0
theorem c0 : packetSum p0 = v0 := by decide +kernel

def p1 := ((packets block18).drop 48).take 48
def v1 : Nat × Nat := eval% packetSum p1
theorem c1 : packetSum p1 = v1 := by decide +kernel

def p2 := ((packets block18).drop 96).take 48
def v2 : Nat × Nat := eval% packetSum p2
theorem c2 : packetSum p2 = v2 := by decide +kernel

def p3 := ((packets block18).drop 144).take 48
def v3 : Nat × Nat := eval% packetSum p3
theorem c3 : packetSum p3 = v3 := by decide +kernel

def p4 := ((packets block18).drop 192).take 48
def v4 : Nat × Nat := eval% packetSum p4
theorem c4 : packetSum p4 = v4 := by decide +kernel

def p5 := ((packets block18).drop 240).take 48
def v5 : Nat × Nat := eval% packetSum p5
theorem c5 : packetSum p5 = v5 := by decide +kernel

def p6 := ((packets block18).drop 288).take 48
def v6 : Nat × Nat := eval% packetSum p6
theorem c6 : packetSum p6 = v6 := by decide +kernel

def p7 := ((packets block18).drop 336).take 48
def v7 : Nat × Nat := eval% packetSum p7
theorem c7 : packetSum p7 = v7 := by decide +kernel

def p8 := ((packets block18).drop 384).take 48
def v8 : Nat × Nat := eval% packetSum p8
theorem c8 : packetSum p8 = v8 := by decide +kernel

def p9 := ((packets block18).drop 432).take 48
def v9 : Nat × Nat := eval% packetSum p9
theorem c9 : packetSum p9 = v9 := by decide +kernel

def p10 := ((packets block18).drop 480).take 48
def v10 : Nat × Nat := eval% packetSum p10
theorem c10 : packetSum p10 = v10 := by decide +kernel

def p11 := ((packets block18).drop 528).take 48
def v11 : Nat × Nat := eval% packetSum p11
theorem c11 : packetSum p11 = v11 := by decide +kernel

def p12 := ((packets block18).drop 576).take 48
def v12 : Nat × Nat := eval% packetSum p12
theorem c12 : packetSum p12 = v12 := by decide +kernel

def p13 := ((packets block18).drop 624).take 48
def v13 : Nat × Nat := eval% packetSum p13
theorem c13 : packetSum p13 = v13 := by decide +kernel

def p14 := ((packets block18).drop 672).take 48
def v14 : Nat × Nat := eval% packetSum p14
theorem c14 : packetSum p14 = v14 := by decide +kernel

def p15 := ((packets block18).drop 720).take 48
def v15 : Nat × Nat := eval% packetSum p15
theorem c15 : packetSum p15 = v15 := by decide +kernel

def p16 := ((packets block18).drop 768).take 48
def v16 : Nat × Nat := eval% packetSum p16
theorem c16 : packetSum p16 = v16 := by decide +kernel

def p17 := ((packets block18).drop 816).take 48
def v17 : Nat × Nat := eval% packetSum p17
theorem c17 : packetSum p17 = v17 := by decide +kernel

def p18 := ((packets block18).drop 864).take 48
def v18 : Nat × Nat := eval% packetSum p18
theorem c18 : packetSum p18 = v18 := by decide +kernel

def p19 := ((packets block18).drop 912).take 48
def v19 : Nat × Nat := eval% packetSum p19
theorem c19 : packetSum p19 = v19 := by decide +kernel

def p20 := ((packets block18).drop 960).take 48
def v20 : Nat × Nat := eval% packetSum p20
theorem c20 : packetSum p20 = v20 := by decide +kernel

def p21 := ((packets block18).drop 1008).take 48
def v21 : Nat × Nat := eval% packetSum p21
theorem c21 : packetSum p21 = v21 := by decide +kernel

def p22 := ((packets block18).drop 1056).take 48
def v22 : Nat × Nat := eval% packetSum p22
theorem c22 : packetSum p22 = v22 := by decide +kernel

def p23 := ((packets block18).drop 1104).take 48
def v23 : Nat × Nat := eval% packetSum p23
theorem c23 : packetSum p23 = v23 := by decide +kernel

def p24 := ((packets block18).drop 1152).take 48
def v24 : Nat × Nat := eval% packetSum p24
theorem c24 : packetSum p24 = v24 := by decide +kernel

def p25 := ((packets block18).drop 1200).take 48
def v25 : Nat × Nat := eval% packetSum p25
theorem c25 : packetSum p25 = v25 := by decide +kernel

def p26 := ((packets block18).drop 1248).take 48
def v26 : Nat × Nat := eval% packetSum p26
theorem c26 : packetSum p26 = v26 := by decide +kernel

def p27 := ((packets block18).drop 1296).take 48
def v27 : Nat × Nat := eval% packetSum p27
theorem c27 : packetSum p27 = v27 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check18
