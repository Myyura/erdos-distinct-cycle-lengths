module
public import DistinctCycleLengths.V2K14MovingWordCheckParts15
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts15

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check15

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7]
theorem layout : pieces.flatten = packets block15 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7]
  rfl

private theorem localValid0 : block15Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block15Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block15Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block15Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block15Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block15Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block15Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block15Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block15Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block15Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block15Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block15Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block15Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block15Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block15Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block15Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block15Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block15Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block15Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block15Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block15Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block15Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block15Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block15Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block15Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block15Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block15Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block15Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block15Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block15Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block15Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block15Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block15.all (admissibleRow 15365) = true := by
  simp [block15,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check15
