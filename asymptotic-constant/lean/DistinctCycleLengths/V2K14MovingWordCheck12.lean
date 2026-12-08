module
public import DistinctCycleLengths.V2K14MovingWordCheckParts12
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts12

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check12

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5]
theorem layout : pieces.flatten = packets block12 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5] = _
  simp only [c0,c1,c2,c3,c4,c5]
  rfl

private theorem localValid0 : block12Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block12Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block12Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block12Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block12Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block12Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block12Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block12Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block12Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block12Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block12Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block12Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block12Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block12Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block12Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block12Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block12Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block12Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block12Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block12Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block12Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block12Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block12Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block12Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block12Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block12Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block12Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block12Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block12Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block12Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block12Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block12Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block12.all (admissibleRow 15365) = true := by
  simp [block12,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check12
