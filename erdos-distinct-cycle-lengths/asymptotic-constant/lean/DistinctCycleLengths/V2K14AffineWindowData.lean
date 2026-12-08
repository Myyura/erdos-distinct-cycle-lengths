module
public import DistinctCycleLengths.V2K14WindowBounds
public import DistinctCycleLengths.V2K14FixedAffine
public import DistinctCycleLengths.V2K14MovingAffine

/-! Check the two endpoint bounds on each block of affine input rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed V2K14Moving

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fixed0 : V2K14FixedAffine00.rows.all rowOK = true := by decide +kernel

private theorem fixed1 : V2K14FixedAffine01.rows.all rowOK = true := by decide +kernel

private theorem fixed2 : V2K14FixedAffine02.rows.all rowOK = true := by decide +kernel

private theorem fixed3 : V2K14FixedAffine03.rows.all rowOK = true := by decide +kernel

private theorem fixed4 : V2K14FixedAffine04.rows.all rowOK = true := by decide +kernel

private theorem fixed5 : V2K14FixedAffine05.rows.all rowOK = true := by decide +kernel

private theorem fixed6 : V2K14FixedAffine06.rows.all rowOK = true := by decide +kernel

private theorem fixed7 : V2K14FixedAffine07.rows.all rowOK = true := by decide +kernel

private theorem fixed8 : V2K14FixedAffine08.rows.all rowOK = true := by decide +kernel

private theorem fixed9 : V2K14FixedAffine09.rows.all rowOK = true := by decide +kernel

private theorem fixed10 : V2K14FixedAffine10.rows.all rowOK = true := by decide +kernel

private theorem fixed11 : V2K14FixedAffine11.rows.all rowOK = true := by decide +kernel

private theorem fixed12 : V2K14FixedAffine12.rows.all rowOK = true := by decide +kernel

private theorem fixed13 : V2K14FixedAffine13.rows.all rowOK = true := by decide +kernel

theorem fixed_ends : affineRows.all rowOK = true := by
  simp only [affineRows,List.all_append,fixed0,fixed1,fixed2,fixed3,fixed4,fixed5,fixed6,fixed7,fixed8,fixed9,fixed10,fixed11,fixed12,fixed13, Bool.and_self]

private theorem moving0 : V2K14MovingAffine00.rows.all rowOK = true := by decide +kernel

private theorem moving1 : V2K14MovingAffine01.rows.all rowOK = true := by decide +kernel

private theorem moving2 : V2K14MovingAffine02.rows.all rowOK = true := by decide +kernel

private theorem moving3 : V2K14MovingAffine03.rows.all rowOK = true := by decide +kernel

private theorem moving4 : V2K14MovingAffine04.rows.all rowOK = true := by decide +kernel

private theorem moving5 : V2K14MovingAffine05.rows.all rowOK = true := by decide +kernel

private theorem moving6 : V2K14MovingAffine06.rows.all rowOK = true := by decide +kernel

private theorem moving7 : V2K14MovingAffine07.rows.all rowOK = true := by decide +kernel

private theorem moving8 : V2K14MovingAffine08.rows.all rowOK = true := by decide +kernel

private theorem moving9 : V2K14MovingAffine09.rows.all rowOK = true := by decide +kernel

private theorem moving10 : V2K14MovingAffine10.rows.all rowOK = true := by decide +kernel

private theorem moving11 : V2K14MovingAffine11.rows.all rowOK = true := by decide +kernel

private theorem moving12 : V2K14MovingAffine12.rows.all rowOK = true := by decide +kernel

private theorem moving13 : V2K14MovingAffine13.rows.all rowOK = true := by decide +kernel

private theorem moving14 : V2K14MovingAffine14.rows.all rowOK = true := by decide +kernel

private theorem moving15 : V2K14MovingAffine15.rows.all rowOK = true := by decide +kernel

private theorem moving16 : V2K14MovingAffine16.rows.all rowOK = true := by decide +kernel

private theorem moving17 : V2K14MovingAffine17.rows.all rowOK = true := by decide +kernel

private theorem moving18 : V2K14MovingAffine18.rows.all rowOK = true := by decide +kernel

private theorem moving19 : V2K14MovingAffine19.rows.all rowOK = true := by decide +kernel

private theorem moving20 : V2K14MovingAffine20.rows.all rowOK = true := by decide +kernel

private theorem moving21 : V2K14MovingAffine21.rows.all rowOK = true := by decide +kernel

private theorem moving22 : V2K14MovingAffine22.rows.all rowOK = true := by decide +kernel

private theorem moving23 : V2K14MovingAffine23.rows.all rowOK = true := by decide +kernel

private theorem moving24 : V2K14MovingAffine24.rows.all rowOK = true := by decide +kernel

theorem moving_ends : V2K14Moving.rows.all rowOK = true := by
  simp only [V2K14Moving.rows,List.all_append,moving0,moving1,moving2,moving3,moving4,moving5,moving6,moving7,moving8,moving9,moving10,moving11,moving12,moving13,moving14,moving15,moving16,moving17,moving18,moving19,moving20,moving21,moving22,moving23,moving24, Bool.and_self]

end DistinctCycleLengths.V2K14.Window
