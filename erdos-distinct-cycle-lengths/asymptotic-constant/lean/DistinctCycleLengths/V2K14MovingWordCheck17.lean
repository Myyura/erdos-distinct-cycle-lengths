module
public import DistinctCycleLengths.V2K14MovingWordCheckParts17
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts17

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check17

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13]
theorem layout : pieces.flatten = packets block17 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7,packetSum p8,packetSum p9,packetSum p10,packetSum p11,packetSum p12,packetSum p13] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13]
  rfl

private theorem localValid0 : block17Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block17Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block17Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block17Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block17Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block17Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block17Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block17Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block17Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block17Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block17Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block17Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block17Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block17Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block17Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block17Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block17Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block17Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block17Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block17Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block17Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block17Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block17Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block17Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block17Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block17Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block17Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block17Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block17Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block17Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block17Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block17Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block17.all (admissibleRow 15365) = true := by
  simp [block17,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check17
