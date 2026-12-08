module
public import DistinctCycleLengths.V2K14MovingWordCheckParts00
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts00

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check00

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3]
theorem layout : pieces.flatten = packets block00 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3] = _
  simp only [c0,c1,c2,c3]
  rfl

private theorem localValid0 : block00Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block00Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block00Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block00Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block00Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block00Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block00Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block00Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block00Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block00Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block00Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block00Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block00Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block00Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block00Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block00Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block00Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block00Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block00Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block00Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block00Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block00Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block00Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block00Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block00Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block00Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block00Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block00Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block00Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block00Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block00Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block00Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block00.all (admissibleRow 15365) = true := by
  simp [block00,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check00
