module
public import Mathlib.Tactic.Eval
public import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingWord
public meta import DistinctCycleLengths.V2K14MovingHistogram22
public import DistinctCycleLengths.V2K14MovingHistogram22

/-! The interpreter proposes compact integers. The kernel checks each one. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check22

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def p0 := ((packets block22).drop 0).take 48
def v0 : Nat × Nat := eval% packetSum p0
theorem c0 : packetSum p0 = v0 := by decide +kernel

def p1 := ((packets block22).drop 48).take 48
def v1 : Nat × Nat := eval% packetSum p1
theorem c1 : packetSum p1 = v1 := by decide +kernel

def p2 := ((packets block22).drop 96).take 48
def v2 : Nat × Nat := eval% packetSum p2
theorem c2 : packetSum p2 = v2 := by decide +kernel

def p3 := ((packets block22).drop 144).take 48
def v3 : Nat × Nat := eval% packetSum p3
theorem c3 : packetSum p3 = v3 := by decide +kernel

def p4 := ((packets block22).drop 192).take 48
def v4 : Nat × Nat := eval% packetSum p4
theorem c4 : packetSum p4 = v4 := by decide +kernel

def p5 := ((packets block22).drop 240).take 48
def v5 : Nat × Nat := eval% packetSum p5
theorem c5 : packetSum p5 = v5 := by decide +kernel

def p6 := ((packets block22).drop 288).take 48
def v6 : Nat × Nat := eval% packetSum p6
theorem c6 : packetSum p6 = v6 := by decide +kernel

def p7 := ((packets block22).drop 336).take 48
def v7 : Nat × Nat := eval% packetSum p7
theorem c7 : packetSum p7 = v7 := by decide +kernel

def p8 := ((packets block22).drop 384).take 48
def v8 : Nat × Nat := eval% packetSum p8
theorem c8 : packetSum p8 = v8 := by decide +kernel

def p9 := ((packets block22).drop 432).take 48
def v9 : Nat × Nat := eval% packetSum p9
theorem c9 : packetSum p9 = v9 := by decide +kernel

def p10 := ((packets block22).drop 480).take 48
def v10 : Nat × Nat := eval% packetSum p10
theorem c10 : packetSum p10 = v10 := by decide +kernel

def p11 := ((packets block22).drop 528).take 48
def v11 : Nat × Nat := eval% packetSum p11
theorem c11 : packetSum p11 = v11 := by decide +kernel

def p12 := ((packets block22).drop 576).take 48
def v12 : Nat × Nat := eval% packetSum p12
theorem c12 : packetSum p12 = v12 := by decide +kernel

def p13 := ((packets block22).drop 624).take 48
def v13 : Nat × Nat := eval% packetSum p13
theorem c13 : packetSum p13 = v13 := by decide +kernel

def p14 := ((packets block22).drop 672).take 48
def v14 : Nat × Nat := eval% packetSum p14
theorem c14 : packetSum p14 = v14 := by decide +kernel

def p15 := ((packets block22).drop 720).take 48
def v15 : Nat × Nat := eval% packetSum p15
theorem c15 : packetSum p15 = v15 := by decide +kernel

def p16 := ((packets block22).drop 768).take 48
def v16 : Nat × Nat := eval% packetSum p16
theorem c16 : packetSum p16 = v16 := by decide +kernel

def p17 := ((packets block22).drop 816).take 48
def v17 : Nat × Nat := eval% packetSum p17
theorem c17 : packetSum p17 = v17 := by decide +kernel

def p18 := ((packets block22).drop 864).take 48
def v18 : Nat × Nat := eval% packetSum p18
theorem c18 : packetSum p18 = v18 := by decide +kernel

def p19 := ((packets block22).drop 912).take 48
def v19 : Nat × Nat := eval% packetSum p19
theorem c19 : packetSum p19 = v19 := by decide +kernel

def p20 := ((packets block22).drop 960).take 48
def v20 : Nat × Nat := eval% packetSum p20
theorem c20 : packetSum p20 = v20 := by decide +kernel

def p21 := ((packets block22).drop 1008).take 48
def v21 : Nat × Nat := eval% packetSum p21
theorem c21 : packetSum p21 = v21 := by decide +kernel

def p22 := ((packets block22).drop 1056).take 48
def v22 : Nat × Nat := eval% packetSum p22
theorem c22 : packetSum p22 = v22 := by decide +kernel

def p23 := ((packets block22).drop 1104).take 48
def v23 : Nat × Nat := eval% packetSum p23
theorem c23 : packetSum p23 = v23 := by decide +kernel

def p24 := ((packets block22).drop 1152).take 48
def v24 : Nat × Nat := eval% packetSum p24
theorem c24 : packetSum p24 = v24 := by decide +kernel

def p25 := ((packets block22).drop 1200).take 48
def v25 : Nat × Nat := eval% packetSum p25
theorem c25 : packetSum p25 = v25 := by decide +kernel

def p26 := ((packets block22).drop 1248).take 48
def v26 : Nat × Nat := eval% packetSum p26
theorem c26 : packetSum p26 = v26 := by decide +kernel

def p27 := ((packets block22).drop 1296).take 48
def v27 : Nat × Nat := eval% packetSum p27
theorem c27 : packetSum p27 = v27 := by decide +kernel

def p28 := ((packets block22).drop 1344).take 48
def v28 : Nat × Nat := eval% packetSum p28
theorem c28 : packetSum p28 = v28 := by decide +kernel

def p29 := ((packets block22).drop 1392).take 48
def v29 : Nat × Nat := eval% packetSum p29
theorem c29 : packetSum p29 = v29 := by decide +kernel

def p30 := ((packets block22).drop 1440).take 48
def v30 : Nat × Nat := eval% packetSum p30
theorem c30 : packetSum p30 = v30 := by decide +kernel

def p31 := ((packets block22).drop 1488).take 48
def v31 : Nat × Nat := eval% packetSum p31
theorem c31 : packetSum p31 = v31 := by decide +kernel

def p32 := ((packets block22).drop 1536).take 48
def v32 : Nat × Nat := eval% packetSum p32
theorem c32 : packetSum p32 = v32 := by decide +kernel

def p33 := ((packets block22).drop 1584).take 48
def v33 : Nat × Nat := eval% packetSum p33
theorem c33 : packetSum p33 = v33 := by decide +kernel

def p34 := ((packets block22).drop 1632).take 48
def v34 : Nat × Nat := eval% packetSum p34
theorem c34 : packetSum p34 = v34 := by decide +kernel

def p35 := ((packets block22).drop 1680).take 48
def v35 : Nat × Nat := eval% packetSum p35
theorem c35 : packetSum p35 = v35 := by decide +kernel

def p36 := ((packets block22).drop 1728).take 48
def v36 : Nat × Nat := eval% packetSum p36
theorem c36 : packetSum p36 = v36 := by decide +kernel

def p37 := ((packets block22).drop 1776).take 48
def v37 : Nat × Nat := eval% packetSum p37
theorem c37 : packetSum p37 = v37 := by decide +kernel

def p38 := ((packets block22).drop 1824).take 48
def v38 : Nat × Nat := eval% packetSum p38
theorem c38 : packetSum p38 = v38 := by decide +kernel

def p39 := ((packets block22).drop 1872).take 48
def v39 : Nat × Nat := eval% packetSum p39
theorem c39 : packetSum p39 = v39 := by decide +kernel

def p40 := ((packets block22).drop 1920).take 48
def v40 : Nat × Nat := eval% packetSum p40
theorem c40 : packetSum p40 = v40 := by decide +kernel

def p41 := ((packets block22).drop 1968).take 48
def v41 : Nat × Nat := eval% packetSum p41
theorem c41 : packetSum p41 = v41 := by decide +kernel

def p42 := ((packets block22).drop 2016).take 48
def v42 : Nat × Nat := eval% packetSum p42
theorem c42 : packetSum p42 = v42 := by decide +kernel

def p43 := ((packets block22).drop 2064).take 48
def v43 : Nat × Nat := eval% packetSum p43
theorem c43 : packetSum p43 = v43 := by decide +kernel

def p44 := ((packets block22).drop 2112).take 48
def v44 : Nat × Nat := eval% packetSum p44
theorem c44 : packetSum p44 = v44 := by decide +kernel

def p45 := ((packets block22).drop 2160).take 48
def v45 : Nat × Nat := eval% packetSum p45
theorem c45 : packetSum p45 = v45 := by decide +kernel

def p46 := ((packets block22).drop 2208).take 48
def v46 : Nat × Nat := eval% packetSum p46
theorem c46 : packetSum p46 = v46 := by decide +kernel

def p47 := ((packets block22).drop 2256).take 48
def v47 : Nat × Nat := eval% packetSum p47
theorem c47 : packetSum p47 = v47 := by decide +kernel

def p48 := ((packets block22).drop 2304).take 48
def v48 : Nat × Nat := eval% packetSum p48
theorem c48 : packetSum p48 = v48 := by decide +kernel

def p49 := ((packets block22).drop 2352).take 48
def v49 : Nat × Nat := eval% packetSum p49
theorem c49 : packetSum p49 = v49 := by decide +kernel

def p50 := ((packets block22).drop 2400).take 48
def v50 : Nat × Nat := eval% packetSum p50
theorem c50 : packetSum p50 = v50 := by decide +kernel

def p51 := ((packets block22).drop 2448).take 48
def v51 : Nat × Nat := eval% packetSum p51
theorem c51 : packetSum p51 = v51 := by decide +kernel

def p52 := ((packets block22).drop 2496).take 48
def v52 : Nat × Nat := eval% packetSum p52
theorem c52 : packetSum p52 = v52 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check22
