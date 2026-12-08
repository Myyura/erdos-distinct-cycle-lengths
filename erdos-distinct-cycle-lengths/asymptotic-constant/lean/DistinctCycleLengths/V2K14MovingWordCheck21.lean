module
public import DistinctCycleLengths.V2K14MovingWordCheckParts21
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts21

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check21

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36]
theorem layout : pieces.flatten = packets block21 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7,packetSum p8,packetSum p9,packetSum p10,packetSum p11,packetSum p12,packetSum p13,packetSum p14,packetSum p15,packetSum p16,packetSum p17,packetSum p18,packetSum p19,packetSum p20,packetSum p21,packetSum p22,packetSum p23,packetSum p24,packetSum p25,packetSum p26,packetSum p27,packetSum p28,packetSum p29,packetSum p30,packetSum p31,packetSum p32,packetSum p33,packetSum p34,packetSum p35,packetSum p36] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36]
  rfl

private theorem localValid0 : block21Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block21Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block21Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block21Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block21Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block21Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block21Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block21Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block21Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block21Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block21Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block21Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block21Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block21Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block21Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block21Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block21Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block21Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block21Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block21Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block21Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block21Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block21Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block21Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block21Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block21Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block21Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block21Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block21Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block21Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block21Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block21Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block21.all (admissibleRow 15365) = true := by
  simp [block21,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check21
