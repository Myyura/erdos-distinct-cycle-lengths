module
public import DistinctCycleLengths.V2K14MovingWordCheckParts01
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts01

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check01

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3]
theorem layout : pieces.flatten = packets block01 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3] = _
  simp only [c0,c1,c2,c3]
  rfl

private theorem localValid0 : block01Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block01Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block01Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block01Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block01Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block01Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block01Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block01Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block01Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block01Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block01Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block01Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block01Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block01Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block01Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block01Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block01Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block01Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block01Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block01Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block01Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block01Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block01Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block01Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block01Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block01Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block01Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block01Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block01Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block01Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block01Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block01Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block01.all (admissibleRow 15365) = true := by
  simp [block01,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check01
