module
public import DistinctCycleLengths.V2K14MovingWordCheckParts09
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts09

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check09

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5]
theorem layout : pieces.flatten = packets block09 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5] = _
  simp only [c0,c1,c2,c3,c4,c5]
  rfl

private theorem localValid0 : block09Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block09Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block09Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block09Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block09Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block09Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block09Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block09Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block09Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block09Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block09Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block09Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block09Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block09Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block09Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block09Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block09Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block09Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block09Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block09Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block09Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block09Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block09Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block09Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block09Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block09Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block09Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block09Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block09Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block09Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block09Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block09Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block09.all (admissibleRow 15365) = true := by
  simp [block09,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check09
