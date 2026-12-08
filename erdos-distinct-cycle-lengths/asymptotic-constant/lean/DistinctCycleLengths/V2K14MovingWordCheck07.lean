module
public import DistinctCycleLengths.V2K14MovingWordCheckParts07
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts07

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check07

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4]
theorem layout : pieces.flatten = packets block07 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4] = _
  simp only [c0,c1,c2,c3,c4]
  rfl

private theorem localValid0 : block07Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block07Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block07Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block07Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block07Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block07Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block07Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block07Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block07Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block07Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block07Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block07Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block07Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block07Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block07Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block07Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block07Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block07Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block07Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block07Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block07Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block07Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block07Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block07Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block07Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block07Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block07Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block07Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block07Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block07Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block07Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block07Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block07.all (admissibleRow 15365) = true := by
  simp [block07,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check07
