module
public import DistinctCycleLengths.V2K14MovingWordCheckParts24
public meta import DistinctCycleLengths.V2K14MovingWordCheckParts24

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check24

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pieces := [p0,p1,p2,p3,p4,p5,p6]
theorem layout : pieces.flatten = packets block24 := by decide +kernel
def value : Nat × Nat := sumWords [v0,v1,v2,v3,v4,v5,v6]
theorem exactSum : sumWords (pieces.map packetSum) = value := by
  change sumWords [packetSum p0,packetSum p1,packetSum p2,packetSum p3,packetSum p4,packetSum p5,packetSum p6] = _
  simp only [c0,c1,c2,c3,c4,c5,c6]
  rfl

private theorem localValid0 : block24Rows000.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid4 : block24Rows004.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid8 : block24Rows008.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid12 : block24Rows012.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid16 : block24Rows016.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid20 : block24Rows020.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid24 : block24Rows024.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid28 : block24Rows028.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid32 : block24Rows032.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid36 : block24Rows036.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid40 : block24Rows040.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid44 : block24Rows044.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid48 : block24Rows048.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid52 : block24Rows052.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid56 : block24Rows056.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid60 : block24Rows060.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid64 : block24Rows064.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid68 : block24Rows068.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid72 : block24Rows072.all (admissibleRow 15365) = true := by decide +kernel
private theorem localValid76 : block24Rows076.all (admissibleRow 15365) = true := by decide +kernel
theorem valid : block24.all (admissibleRow 15365) = true := by
  simp [block24,localValid0,localValid4,localValid8,localValid12,localValid16,localValid20,localValid24,localValid28,localValid32,localValid36,localValid40,localValid44,localValid48,localValid52,localValid56,localValid60,localValid64,localValid68,localValid72,localValid76]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram.Check24
