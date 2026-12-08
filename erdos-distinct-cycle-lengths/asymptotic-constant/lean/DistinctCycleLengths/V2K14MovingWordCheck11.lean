module
public import DistinctCycleLengths.V2K14MovingWordCheckParts11
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts11

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check11

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4]
theorem layout : pieces.flatten = packets block11 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4] = _
  simp only [c0,c1,c2,c3,c4]
  rfl

private theorem localValid0 : block11Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block11Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block11Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block11Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block11Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block11Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block11Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block11Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block11Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block11Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block11Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block11Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block11Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block11Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block11Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block11Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block11Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block11Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block11Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block11Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block11Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block11Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block11Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block11Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block11Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block11Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block11Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block11Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block11Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block11Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block11Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block11Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block11.all (admissibleRow 15365) = true := by
  simp [block11,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check11
