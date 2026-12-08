module
public import DistinctCycleLengths.V2K14MovingWordCheckParts05
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts05

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check05

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3]
theorem layout : pieces.flatten = packets block05 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3] = _
  simp only [c0,c1,c2,c3]
  rfl

private theorem localValid0 : block05Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block05Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block05Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block05Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block05Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block05Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block05Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block05Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block05Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block05Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block05Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block05Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block05Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block05Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block05Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block05Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block05Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block05Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block05Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block05Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block05Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block05Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block05Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block05Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block05Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block05Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block05Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block05Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block05Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block05Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block05Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block05Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block05.all (admissibleRow 15365) = true := by
  simp [block05,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check05
