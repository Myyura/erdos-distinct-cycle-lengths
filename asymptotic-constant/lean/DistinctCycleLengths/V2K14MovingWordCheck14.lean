module
public import DistinctCycleLengths.V2K14MovingWordCheckParts14
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts14

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check14

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5]
theorem layout : pieces.flatten = packets block14 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5] = _
  simp only [c0,c1,c2,c3,c4,c5]
  rfl

private theorem localValid0 : block14Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block14Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block14Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block14Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block14Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block14Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block14Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block14Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block14Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block14Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block14Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block14Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block14Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block14Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block14Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block14Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block14Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block14Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block14Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block14Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block14Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block14Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block14Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block14Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block14Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block14Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block14Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block14Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block14Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block14Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block14Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block14Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block14.all (admissibleRow 15365) = true := by
  simp [block14,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check14
