module
public import DistinctCycleLengths.V2K14MovingWordCheckParts06
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts06

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check06

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3]
theorem layout : pieces.flatten = packets block06 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3] = _
  simp only [c0,c1,c2,c3]
  rfl

private theorem localValid0 : block06Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block06Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block06Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block06Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block06Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block06Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block06Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block06Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block06Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block06Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block06Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block06Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block06Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block06Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block06Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block06Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block06Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block06Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block06Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block06Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block06Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block06Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block06Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block06Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block06Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block06Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block06Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block06Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block06Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block06Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block06Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block06Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block06.all (admissibleRow 15365) = true := by
  simp [block06,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check06
