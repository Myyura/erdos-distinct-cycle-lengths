module
public import DistinctCycleLengths.V2K14MovingWordCheckParts04
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts04

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check04

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4]
theorem layout : pieces.flatten = packets block04 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4] = _
  simp only [c0,c1,c2,c3,c4]
  rfl

private theorem localValid0 : block04Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block04Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block04Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block04Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block04Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block04Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block04Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block04Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block04Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block04Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block04Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block04Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block04Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block04Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block04Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block04Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block04Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block04Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block04Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block04Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block04Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block04Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block04Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block04Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block04Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block04Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block04Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block04Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block04Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block04Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block04Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block04Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block04.all (admissibleRow 15365) = true := by
  simp [block04,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check04
