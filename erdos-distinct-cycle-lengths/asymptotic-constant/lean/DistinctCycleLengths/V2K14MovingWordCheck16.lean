module
public import DistinctCycleLengths.V2K14MovingWordCheckParts16
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts16

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check16

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17]
theorem layout : pieces.flatten = packets block16 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7,packetSum p8,packetSum p9,packetSum p10,packetSum p11,packetSum p12,packetSum p13,packetSum p14,packetSum p15,packetSum p16,packetSum p17] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17]
  rfl

private theorem localValid0 : block16Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block16Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block16Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block16Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block16Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block16Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block16Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block16Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block16Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block16Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block16Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block16Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block16Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block16Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block16Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block16Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block16Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block16Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block16Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block16Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block16Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block16Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block16Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block16Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block16Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block16Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block16Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block16Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block16Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block16Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block16Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block16Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block16.all (admissibleRow 15365) = true := by
  simp [block16,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check16
