module
public import DistinctCycleLengths.V2K14MovingWordCheckParts03
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts03

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check03

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4]
theorem layout : pieces.flatten = packets block03 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4] = _
  simp only [c0,c1,c2,c3,c4]
  rfl

private theorem localValid0 : block03Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block03Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block03Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block03Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block03Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block03Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block03Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block03Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block03Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block03Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block03Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block03Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block03Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block03Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block03Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block03Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block03Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block03Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block03Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block03Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block03Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block03Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block03Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block03Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block03Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block03Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block03Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block03Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block03Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block03Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block03Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block03Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block03.all (admissibleRow 15365) = true := by
  simp [block03,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check03
