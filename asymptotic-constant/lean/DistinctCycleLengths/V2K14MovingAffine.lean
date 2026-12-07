module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2K14MovingAffine24

/-! The actual connected affine graph laws for the entire moving layer. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving
open V2K14Fixed

def rows := V2K14MovingAffine00.rows ++ V2K14MovingAffine01.rows ++ V2K14MovingAffine02.rows ++ V2K14MovingAffine03.rows ++ V2K14MovingAffine04.rows ++ V2K14MovingAffine05.rows ++ V2K14MovingAffine06.rows ++ V2K14MovingAffine07.rows ++ V2K14MovingAffine08.rows ++ V2K14MovingAffine09.rows ++ V2K14MovingAffine10.rows ++ V2K14MovingAffine11.rows ++ V2K14MovingAffine12.rows ++ V2K14MovingAffine13.rows ++ V2K14MovingAffine14.rows ++ V2K14MovingAffine15.rows ++ V2K14MovingAffine16.rows ++ V2K14MovingAffine17.rows ++ V2K14MovingAffine18.rows ++ V2K14MovingAffine19.rows ++ V2K14MovingAffine20.rows ++ V2K14MovingAffine21.rows ++ V2K14MovingAffine22.rows ++ V2K14MovingAffine23.rows ++ V2K14MovingAffine24.rows

theorem count : rows.length = 3106 := by
  simp [rows,V2K14MovingAffine00.count,V2K14MovingAffine01.count,V2K14MovingAffine02.count,V2K14MovingAffine03.count,V2K14MovingAffine04.count,V2K14MovingAffine05.count,V2K14MovingAffine06.count,V2K14MovingAffine07.count,V2K14MovingAffine08.count,V2K14MovingAffine09.count,V2K14MovingAffine10.count,V2K14MovingAffine11.count,V2K14MovingAffine12.count,V2K14MovingAffine13.count,V2K14MovingAffine14.count,V2K14MovingAffine15.count,V2K14MovingAffine16.count,V2K14MovingAffine17.count,V2K14MovingAffine18.count,V2K14MovingAffine19.count,V2K14MovingAffine20.count,V2K14MovingAffine21.count,V2K14MovingAffine22.count,V2K14MovingAffine23.count,V2K14MovingAffine24.count]

theorem valid : rows.all AffineRow.valid = true := by
  simp [rows,V2K14MovingAffine00.valid,V2K14MovingAffine01.valid,V2K14MovingAffine02.valid,V2K14MovingAffine03.valid,V2K14MovingAffine04.valid,V2K14MovingAffine05.valid,V2K14MovingAffine06.valid,V2K14MovingAffine07.valid,V2K14MovingAffine08.valid,V2K14MovingAffine09.valid,V2K14MovingAffine10.valid,V2K14MovingAffine11.valid,V2K14MovingAffine12.valid,V2K14MovingAffine13.valid,V2K14MovingAffine14.valid,V2K14MovingAffine15.valid,V2K14MovingAffine16.valid,V2K14MovingAffine17.valid,V2K14MovingAffine18.valid,V2K14MovingAffine19.valid,V2K14MovingAffine20.valid,V2K14MovingAffine21.valid,V2K14MovingAffine22.valid,V2K14MovingAffine23.valid,V2K14MovingAffine24.valid]

theorem admissible : (family rows).Admissible := family_admissible rows valid

theorem gain : (rows.map AffineRow.gain).sum = 1068977188055342423441000179801/3200000000000000000000000000000 := by
  norm_num [rows,V2K14MovingAffine00.gain,V2K14MovingAffine01.gain,V2K14MovingAffine02.gain,V2K14MovingAffine03.gain,V2K14MovingAffine04.gain,V2K14MovingAffine05.gain,V2K14MovingAffine06.gain,V2K14MovingAffine07.gain,V2K14MovingAffine08.gain,V2K14MovingAffine09.gain,V2K14MovingAffine10.gain,V2K14MovingAffine11.gain,V2K14MovingAffine12.gain,V2K14MovingAffine13.gain,V2K14MovingAffine14.gain,V2K14MovingAffine15.gain,V2K14MovingAffine16.gain,V2K14MovingAffine17.gain,V2K14MovingAffine18.gain,V2K14MovingAffine19.gain,V2K14MovingAffine20.gain,V2K14MovingAffine21.gain,V2K14MovingAffine22.gain,V2K14MovingAffine23.gain,V2K14MovingAffine24.gain]

theorem rank : (rows.map rankMass).sum = 64155712654372489879481/100000000000000000000000 := by
  norm_num [rows,V2K14MovingAffine00.rank,V2K14MovingAffine01.rank,V2K14MovingAffine02.rank,V2K14MovingAffine03.rank,V2K14MovingAffine04.rank,V2K14MovingAffine05.rank,V2K14MovingAffine06.rank,V2K14MovingAffine07.rank,V2K14MovingAffine08.rank,V2K14MovingAffine09.rank,V2K14MovingAffine10.rank,V2K14MovingAffine11.rank,V2K14MovingAffine12.rank,V2K14MovingAffine13.rank,V2K14MovingAffine14.rank,V2K14MovingAffine15.rank,V2K14MovingAffine16.rank,V2K14MovingAffine17.rank,V2K14MovingAffine18.rank,V2K14MovingAffine19.rank,V2K14MovingAffine20.rank,V2K14MovingAffine21.rank,V2K14MovingAffine22.rank,V2K14MovingAffine23.rank,V2K14MovingAffine24.rank]

theorem integrated_rank : (family rows).integratedRank = (64155712654372489879481/100000000000000000000000:ℝ) := by
  rw [family_rank, rank]
  norm_num

theorem integrated_cost : (family rows).integratedCost = (3036988421824496928845783820199/3200000000000000000000000000000:ℝ) := by
  have h := family_gain rows
  rw [integrated_rank, gain] at h
  norm_num at h ⊢
  linarith

theorem profit : 2*(family rows).integratedRank - (family rows).integratedCost = (1068977188055342423441000179801/3200000000000000000000000000000:ℝ) := by
  rw [family_gain, gain]
  norm_num

end DistinctCycleLengths.V2K14Moving
