module
public import DistinctCycleLengths.V2K14MovingWordCheckParts20
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts20

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check20

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47]
theorem layout : pieces.flatten = packets block20 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7,packetSum p8,packetSum p9,packetSum p10,packetSum p11,packetSum p12,packetSum p13,packetSum p14,packetSum p15,packetSum p16,packetSum p17,packetSum p18,packetSum p19,packetSum p20,packetSum p21,packetSum p22,packetSum p23,packetSum p24,packetSum p25,packetSum p26,packetSum p27,packetSum p28,packetSum p29,packetSum p30,packetSum p31,packetSum p32,packetSum p33,packetSum p34,packetSum p35,packetSum p36,packetSum p37,packetSum p38,packetSum p39,packetSum p40,packetSum p41,packetSum p42,packetSum p43,packetSum p44,packetSum p45,packetSum p46,packetSum p47] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47]
  rfl

private theorem localValid0 : block20Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block20Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block20Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block20Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block20Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block20Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block20Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block20Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block20Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block20Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block20Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block20Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block20Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block20Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block20Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block20Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block20Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block20Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block20Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block20Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block20Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block20Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block20Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block20Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block20Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block20Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block20Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block20Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block20Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block20Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block20Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block20Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block20.all (admissibleRow 15365) = true := by
  simp [block20,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check20
