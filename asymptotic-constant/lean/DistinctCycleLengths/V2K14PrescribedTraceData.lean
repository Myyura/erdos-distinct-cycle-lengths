module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedBandChecks
public import DistinctCycleLengths.V2K14FixedPrescribed
public import DistinctCycleLengths.V2K14FixedRow

/-! The prescribed tetrahedral and bipartite spectra on their original fixed-ledger intervals. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
open DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine V2K14Fixed
set_option maxRecDepth 12000

def kBands : Array Band := #[⟨1260,1268,3,3,0,2,0,0⟩,⟨1264,1272,6,6,1,3,0,0⟩,⟨1896,1904,6,6,4,5,0,0⟩]
def kCuts : Array Cut := #[⟨2074,3,16533,[0]⟩,⟨2087,9,16534,[2]⟩,⟨2128,6,16535,[1]⟩,⟨2154,0,0,[3]⟩,⟨5882,6,16536,[4]⟩,⟨5950,0,0,[5]⟩]
def kTrace : Trace := ⟨207,907376774079919260963301,5000000000000000000000000000,320,8,3,6,
  fun j => (kBands[j]?).getD default,fun j => (kCuts[j]?).getD default⟩
def kBase : AffineRow := ⟨207,907376774079919260963301,5000000000000000000000000000,320,[],[]⟩
theorem k_valid : kTrace.Valid Native.sweep :=
  Trace.valid_of_checks _ _ (by decide) (by decide) (by decide) (by decide)
    (fun j h => (Sweep.checked_range _ 0 3 (by decide +kernel)) j (Nat.zero_le _) h)
    (fun j h => (Sweep.checked_range _ 0 6 (by decide +kernel)) j (Nat.zero_le _) h)

def tBands : Array Band := #[⟨22503,25707,2,3230,0,3,0,0⟩,⟨22698,25902,1,1615,1,4,0,0⟩,⟨24200,27404,1,1615,2,5,0,0⟩,⟨31108,34338,2,3204,6,8,0,0⟩,⟨31264,34468,1,1615,7,9,0,0⟩]
def tCuts : Array Cut := #[⟨959,3230,34597,[0]⟩,⟨968,4845,34598,[2]⟩,⟨1049,6460,34599,[4]⟩,⟨1193,3230,34600,[1]⟩,⟨1210,1615,34601,[3]⟩,⟨1345,0,0,[5]⟩,⟨2002,3204,34602,[6]⟩,⟨2035,4819,34603,[8]⟩,⟨2601,1615,34604,[7]⟩,⟨2615,0,0,[9]⟩]
def tTrace : Trace := ⟨751,1139898405670717103969891,1000000000000000000000000000000,8000,5174460,5,10,
  fun j => (tBands[j]?).getD default,fun j => (tCuts[j]?).getD default⟩
def tBase : AffineRow := ⟨751,1139898405670717103969891,1000000000000000000000000000000,8000,[],[]⟩
theorem t_valid : tTrace.Valid Native.sweep :=
  Trace.valid_of_checks _ _ (by decide) (by decide) (by decide) (by decide)
    (fun j h => (Sweep.checked_range _ 0 5 (by decide +kernel)) j (Nat.zero_le _) h)
    (fun j h => (Sweep.checked_range _ 0 10 (by decide +kernel)) j (Nat.zero_le _) h)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
