module
public import DistinctCycleLengths.V2K14FixedAffine00
public import DistinctCycleLengths.V2K14FixedAffine01
public import DistinctCycleLengths.V2K14FixedAffine02
public import DistinctCycleLengths.V2K14FixedAffine03
public import DistinctCycleLengths.V2K14FixedAffine04
public import DistinctCycleLengths.V2K14FixedAffine05
public import DistinctCycleLengths.V2K14FixedAffine06
public import DistinctCycleLengths.V2K14FixedAffine07
public import DistinctCycleLengths.V2K14FixedAffine08
public import DistinctCycleLengths.V2K14FixedAffine09
public import DistinctCycleLengths.V2K14FixedAffine10
public import DistinctCycleLengths.V2K14FixedAffine11
public import DistinctCycleLengths.V2K14FixedAffine12
public import DistinctCycleLengths.V2K14FixedAffine13

/-! The joint graph laws and exact profit of the 896 affine and dilational fixed rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed

def affineRows := V2K14FixedAffine00.rows ++ V2K14FixedAffine01.rows ++ V2K14FixedAffine02.rows ++ V2K14FixedAffine03.rows ++ V2K14FixedAffine04.rows ++ V2K14FixedAffine05.rows ++ V2K14FixedAffine06.rows ++ V2K14FixedAffine07.rows ++ V2K14FixedAffine08.rows ++ V2K14FixedAffine09.rows ++ V2K14FixedAffine10.rows ++ V2K14FixedAffine11.rows ++ V2K14FixedAffine12.rows ++ V2K14FixedAffine13.rows

theorem affineCount : affineRows.length = 896 := by
  simp [affineRows,V2K14FixedAffine00.count,V2K14FixedAffine01.count,V2K14FixedAffine02.count,V2K14FixedAffine03.count,V2K14FixedAffine04.count,V2K14FixedAffine05.count,V2K14FixedAffine06.count,V2K14FixedAffine07.count,V2K14FixedAffine08.count,V2K14FixedAffine09.count,V2K14FixedAffine10.count,V2K14FixedAffine11.count,V2K14FixedAffine12.count,V2K14FixedAffine13.count]

theorem affineValid : affineRows.all AffineRow.valid = true := by
  simp [affineRows,V2K14FixedAffine00.valid,V2K14FixedAffine01.valid,V2K14FixedAffine02.valid,V2K14FixedAffine03.valid,V2K14FixedAffine04.valid,V2K14FixedAffine05.valid,V2K14FixedAffine06.valid,V2K14FixedAffine07.valid,V2K14FixedAffine08.valid,V2K14FixedAffine09.valid,V2K14FixedAffine10.valid,V2K14FixedAffine11.valid,V2K14FixedAffine12.valid,V2K14FixedAffine13.valid]

theorem affine_admissible : (family affineRows).Admissible := family_admissible _ affineValid

theorem affine_profit : 2*(family affineRows).integratedRank - (family affineRows).integratedCost =
    (121763137088337299757818472591564838619500451075055979/5000000000000000000000000000000000000000000000000000000:ℝ) := by
  rw [family_gain]
  have h : (affineRows.map AffineRow.gain).sum = (121763137088337299757818472591564838619500451075055979/5000000000000000000000000000000000000000000000000000000:ℚ) := by
    norm_num [affineRows,V2K14FixedAffine00.gain,V2K14FixedAffine01.gain,V2K14FixedAffine02.gain,V2K14FixedAffine03.gain,V2K14FixedAffine04.gain,V2K14FixedAffine05.gain,V2K14FixedAffine06.gain,V2K14FixedAffine07.gain,V2K14FixedAffine08.gain,V2K14FixedAffine09.gain,V2K14FixedAffine10.gain,V2K14FixedAffine11.gain,V2K14FixedAffine12.gain,V2K14FixedAffine13.gain]
  rw [h]
  norm_num

end DistinctCycleLengths.V2K14Fixed
