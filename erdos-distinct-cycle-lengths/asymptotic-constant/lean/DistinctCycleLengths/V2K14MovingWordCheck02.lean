module
public import DistinctCycleLengths.V2K14MovingWordCheckParts02
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts02

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check02

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3]
theorem layout : pieces.flatten = packets block02 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3] = _
  simp only [c0,c1,c2,c3]
  rfl

private theorem localValid0 : block02Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block02Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block02Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block02Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block02Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block02Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block02Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block02Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block02Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block02Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block02Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block02Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block02Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block02Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block02Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block02Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block02Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block02Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block02Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block02Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block02Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block02Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block02Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block02Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block02Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block02Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block02Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block02Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block02Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block02Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block02Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block02Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block02.all (admissibleRow 15365) = true := by
  simp [block02,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check02
