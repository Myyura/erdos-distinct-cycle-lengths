module
public import DistinctCycleLengths.V2K14MovingWordCheckParts10
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts10

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check10

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5]
theorem layout : pieces.flatten = packets block10 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5] = _
  simp only [c0,c1,c2,c3,c4,c5]
  rfl

private theorem localValid0 : block10Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block10Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block10Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block10Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block10Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block10Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block10Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block10Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block10Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block10Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block10Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block10Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block10Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block10Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block10Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block10Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block10Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block10Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block10Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block10Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block10Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block10Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block10Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block10Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block10Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block10Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block10Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block10Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block10Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block10Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block10Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block10Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block10.all (admissibleRow 15365) = true := by
  simp [block10,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check10
