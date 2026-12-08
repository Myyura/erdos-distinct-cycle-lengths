module
public import DistinctCycleLengths.V2K14MovingWordCheckParts08
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts08

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check08

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6]
theorem layout : pieces.flatten = packets block08 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6] = _
  simp only [c0,c1,c2,c3,c4,c5,c6]
  rfl

private theorem localValid0 : block08Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block08Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block08Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block08Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block08Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block08Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block08Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block08Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block08Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block08Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block08Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block08Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block08Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block08Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block08Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block08Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block08Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block08Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block08Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block08Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block08Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block08Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block08Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block08Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block08Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block08Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block08Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block08Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block08Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block08Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block08Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block08Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block08.all (admissibleRow 15365) = true := by
  simp [block08,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check08
