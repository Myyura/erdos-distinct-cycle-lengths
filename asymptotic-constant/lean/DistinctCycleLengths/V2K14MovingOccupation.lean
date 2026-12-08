module
public import DistinctCycleLengths.V2K14MovingWordSound
public import DistinctCycleLengths.V2K14MovingHistogram
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14MovingWordCheck00
public import DistinctCycleLengths.V2K14MovingWordCheck01
public import DistinctCycleLengths.V2K14MovingWordCheck02
public import DistinctCycleLengths.V2K14MovingWordCheck03
public import DistinctCycleLengths.V2K14MovingWordCheck04
public import DistinctCycleLengths.V2K14MovingWordCheck05
public import DistinctCycleLengths.V2K14MovingWordCheck06
public import DistinctCycleLengths.V2K14MovingWordCheck07
public import DistinctCycleLengths.V2K14MovingWordCheck08
public import DistinctCycleLengths.V2K14MovingWordCheck09
public import DistinctCycleLengths.V2K14MovingWordCheck10
public import DistinctCycleLengths.V2K14MovingWordCheck11
public import DistinctCycleLengths.V2K14MovingWordCheck12
public import DistinctCycleLengths.V2K14MovingWordCheck13
public import DistinctCycleLengths.V2K14MovingWordCheck14
public import DistinctCycleLengths.V2K14MovingWordCheck15
public import DistinctCycleLengths.V2K14MovingWordCheck16
public import DistinctCycleLengths.V2K14MovingWordCheck17
public import DistinctCycleLengths.V2K14MovingWordCheck18
public import DistinctCycleLengths.V2K14MovingWordCheck19
public import DistinctCycleLengths.V2K14MovingWordCheck20
public import DistinctCycleLengths.V2K14MovingWordCheck21
public import DistinctCycleLengths.V2K14MovingWordCheck22
public import DistinctCycleLengths.V2K14MovingWordCheck23
public import DistinctCycleLengths.V2K14MovingWordCheck24

/-! The complete rounded moving-layer census in the native source order. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem checked00 : blockWord block00 = Check00.value := by
  rw [block_as_packets, ← Check00.layout, packetSum_flatten, Check00.exactSum]

private theorem checked01 : blockWord block01 = Check01.value := by
  rw [block_as_packets, ← Check01.layout, packetSum_flatten, Check01.exactSum]

private theorem checked02 : blockWord block02 = Check02.value := by
  rw [block_as_packets, ← Check02.layout, packetSum_flatten, Check02.exactSum]

private theorem checked03 : blockWord block03 = Check03.value := by
  rw [block_as_packets, ← Check03.layout, packetSum_flatten, Check03.exactSum]

private theorem checked04 : blockWord block04 = Check04.value := by
  rw [block_as_packets, ← Check04.layout, packetSum_flatten, Check04.exactSum]

private theorem checked05 : blockWord block05 = Check05.value := by
  rw [block_as_packets, ← Check05.layout, packetSum_flatten, Check05.exactSum]

private theorem checked06 : blockWord block06 = Check06.value := by
  rw [block_as_packets, ← Check06.layout, packetSum_flatten, Check06.exactSum]

private theorem checked07 : blockWord block07 = Check07.value := by
  rw [block_as_packets, ← Check07.layout, packetSum_flatten, Check07.exactSum]

private theorem checked08 : blockWord block08 = Check08.value := by
  rw [block_as_packets, ← Check08.layout, packetSum_flatten, Check08.exactSum]

private theorem checked09 : blockWord block09 = Check09.value := by
  rw [block_as_packets, ← Check09.layout, packetSum_flatten, Check09.exactSum]

private theorem checked10 : blockWord block10 = Check10.value := by
  rw [block_as_packets, ← Check10.layout, packetSum_flatten, Check10.exactSum]

private theorem checked11 : blockWord block11 = Check11.value := by
  rw [block_as_packets, ← Check11.layout, packetSum_flatten, Check11.exactSum]

private theorem checked12 : blockWord block12 = Check12.value := by
  rw [block_as_packets, ← Check12.layout, packetSum_flatten, Check12.exactSum]

private theorem checked13 : blockWord block13 = Check13.value := by
  rw [block_as_packets, ← Check13.layout, packetSum_flatten, Check13.exactSum]

private theorem checked14 : blockWord block14 = Check14.value := by
  rw [block_as_packets, ← Check14.layout, packetSum_flatten, Check14.exactSum]

private theorem checked15 : blockWord block15 = Check15.value := by
  rw [block_as_packets, ← Check15.layout, packetSum_flatten, Check15.exactSum]

private theorem checked16 : blockWord block16 = Check16.value := by
  rw [block_as_packets, ← Check16.layout, packetSum_flatten, Check16.exactSum]

private theorem checked17 : blockWord block17 = Check17.value := by
  rw [block_as_packets, ← Check17.layout, packetSum_flatten, Check17.exactSum]

private theorem checked18 : blockWord block18 = Check18.value := by
  rw [block_as_packets, ← Check18.layout, packetSum_flatten, Check18.exactSum]

private theorem checked19 : blockWord block19 = Check19.value := by
  rw [block_as_packets, ← Check19.layout, packetSum_flatten, Check19.exactSum]

private theorem checked20 : blockWord block20 = Check20.value := by
  rw [block_as_packets, ← Check20.layout, packetSum_flatten, Check20.exactSum]

private theorem checked21 : blockWord block21 = Check21.value := by
  rw [block_as_packets, ← Check21.layout, packetSum_flatten, Check21.exactSum]

private theorem checked22 : blockWord block22 = Check22.value := by
  rw [block_as_packets, ← Check22.layout, packetSum_flatten, Check22.exactSum]

private theorem checked23 : blockWord block23 = Check23.value := by
  rw [block_as_packets, ← Check23.layout, packetSum_flatten, Check23.exactSum]

private theorem checked24 : blockWord block24 = Check24.value := by
  rw [block_as_packets, ← Check24.layout, packetSum_flatten, Check24.exactSum]

def nativeRows : List PackedRow := block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24
def nativeValue : Nat × Nat := sumWords [Check00.value,Check01.value,Check02.value,Check03.value,Check04.value,Check05.value,Check06.value,Check07.value,Check08.value,Check09.value,Check10.value,Check11.value,Check12.value,Check13.value,Check14.value,Check15.value,Check16.value,Check17.value,Check18.value,Check19.value,Check20.value,Check21.value,Check22.value,Check23.value,Check24.value]

theorem nativeWord : blockWord nativeRows = nativeValue := by
  simp only [nativeRows,blockWord_append,checked00,checked01,checked02,checked03,checked04,checked05,checked06,checked07,checked08,checked09,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24]
  decide +kernel

theorem nativeValid : nativeRows.all (admissibleRow 15365) = true := by
  simp [nativeRows,Check00.valid,Check01.valid,Check02.valid,Check03.valid,Check04.valid,Check05.valid,Check06.valid,Check07.valid,Check08.valid,Check09.valid,Check10.valid,Check11.valid,Check12.valid,Check13.valid,Check14.valid,Check15.valid,Check16.valid,Check17.valid,Check18.valid,Check19.valid,Check20.valid,Check21.valid,Check22.valid,Check23.valid,Check24.valid]

theorem total_rounded_units : nativeValue.1 = 37508433901776373347511268 := by decide +kernel
theorem occupation_eq : nativeValue.2 / (radix-1) = occupation := by decide +kernel

theorem occupation_digit (i : Nat) (hi : i < 15365) : digit occupation i = blockLoad nativeRows i := by
  have bound : (blockWord nativeRows).1 < radix := by rw [nativeWord,total_rounded_units]; decide
  simpa only [nativeWord,occupation_eq] using block_digit nativeRows nativeValid bound i hi

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
