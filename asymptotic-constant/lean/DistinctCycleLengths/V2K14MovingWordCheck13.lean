module
public import DistinctCycleLengths.V2K14MovingWordCheckParts13
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts13

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check13

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6,p7]
theorem layout : pieces.flatten = packets block13 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6,v7]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6,packetSum p7] = _
  simp only [c0,c1,c2,c3,c4,c5,c6,c7]
  rfl

private theorem localValid0 : block13Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block13Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block13Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block13Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block13Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block13Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block13Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block13Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block13Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block13Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block13Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block13Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block13Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block13Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block13Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block13Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block13Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block13Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block13Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block13Rows076.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid80 : block13Rows080.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid84 : block13Rows084.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid88 : block13Rows088.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid92 : block13Rows092.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid96 : block13Rows096.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid100 : block13Rows100.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid104 : block13Rows104.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid108 : block13Rows108.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid112 : block13Rows112.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid116 : block13Rows116.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid120 : block13Rows120.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid124 : block13Rows124.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block13.all (admissibleRow 15365) = true := by
  simp [block13,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76,localValid80,localValid84,localValid88,localValid92,localValid96,localValid100,localValid104,localValid108,localValid112,localValid116,localValid120,localValid124]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check13
