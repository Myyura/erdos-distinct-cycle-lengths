import Q4.Candidate.ProgramPlacement

/-! Executable data for the actual geometric construction. The rational
formulas, finite images, and finite minima are evaluated directly. Existing
geometric certificates are reused only in proof fields, which are erased
from compiled code. Each evaluator agrees exactly with the proof interface. -/
namespace Q4.Candidate.ComputedGeometry
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.MacroLayout Q4.Candidate.SourceChordGeometry
open Q4.Candidate.RankGap Q4.Candidate.OriginalVertexLayout
open Q4.Candidate.ProgramGeometry Q4.Candidate.ProgramCatalog
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramField

/-- The concrete macro set, with the standard decidable rational equality. -/
def macros (n q D : ℕ) : Finset ℚ :=
  ((Finset.univ : Finset (Fin (n*q))).image (fun i => macroParameter n q (-3/4) i.val)) ∪
  ((Finset.univ : Finset (Fin (n*q))).image (fun i => macroParameter n q (5/8) i.val)) ∪
  ((Finset.univ : Finset (Fin D)).image (dummyParameter D))

/-- `OrdinaryNonincident.macroSpacing` already has executable code: it is
the finite minimum of the inserted value one and the nonzero macro gaps. -/
def macroSpacing (A : Finset ℚ) : ℚ := OrdinaryNonincident.macroSpacing A

def programScale (A : Finset ℚ) (W : ℕ) : ℚ :=
  (macroSpacing A)^2/(10000*((W:ℚ)+1))

def cloneScale (A : Finset ℚ) (W B : ℕ) : ℚ :=
  programScale A W*(macroSpacing A)^2/(1000*((B:ℚ)+1))

def parameter (n q D W B : ℕ) (i : Fin (O n q D W)) : ℚ :=
  if he : i.val<n*q*W then
    flatClone n q W (cloneScale (macros n q D) W B) (-3/4) ⟨i.val,he⟩
  else if hd : i.val<n*q*W+D then
    dummyParameter D ⟨i.val-n*q*W,by omega⟩
  else
    flatClone n q W (cloneScale (macros n q D) W B) (5/8) ⟨i.val-(n*q*W+D),by have hi : i.val<n*q*W+D+n*q*W := i.isLt; omega⟩

def originalParameters (n q D W B : ℕ) : Finset ℚ :=
  Finset.univ.image (parameter n q D W B)

def fixedBase (n q D W B : ℕ) : Finset Point :=
  basePoints (originalParameters n q D W B) (frameParameters B)

theorem macros_eq (n q D : ℕ) : macros n q D=MacroLayout.macros n q D := rfl

theorem macroSpacing_eq (A : Finset ℚ) : macroSpacing A=OrdinaryNonincident.macroSpacing A := rfl

theorem programScale_eq (A : Finset ℚ) (W : ℕ) :
    programScale A W=GlobalGeometryScales.programScale A W := rfl

theorem cloneScale_eq (A : Finset ℚ) (W B : ℕ) :
    cloneScale A W B=GlobalGeometryScales.cloneScale A W B := rfl

theorem parameter_eq (n q D W B : ℕ) :
    parameter n q D W B=OriginalVertexLayout.parameter n q D W B := rfl

theorem fixedBase_eq (n q D W B : ℕ) :
    fixedBase n q D W B=OriginalVertexLayout.fixedBase n q D W B := rfl

/-- Parent membership is an explicit finite image of consecutive endpoints. -/
def blockParent {n q D W B : ℕ} (b : Block n q D W B) : Finset (Fin (O n q D W)) :=
  Finset.univ.image (PaletteCounting.endpoint b.start b.fits)

def earlyBlock (n q D W B : ℕ) (hW : 2≤W) (j : Fin (n*q)) : Block n q D W B where
  a := macroParameter n q (-3/4) j.val
  start := j.val*W
  fits := (ProgramGeometry.earlyBlock n q D W B hW j).fits
  mem := (ProgramGeometry.earlyBlock n q D W B hW j).mem
  coordinates := (ProgramGeometry.earlyBlock n q D W B hW j).coordinates

def lateBlock (n q D W B : ℕ) (hW : 2≤W) (j : Fin (n*q)) : Block n q D W B where
  a := macroParameter n q (5/8) j.val
  start := n*q*W+D+j.val*W
  fits := (ProgramGeometry.lateBlock n q D W B hW j).fits
  mem := (ProgramGeometry.lateBlock n q D W B hW j).mem
  coordinates := (ProgramGeometry.lateBlock n q D W B hW j).coordinates

/-- Only the four displayed data fields survive proof erasure. -/
def blockOrdinary {n q D W B : ℕ} (b : Block n q D W B)
    (hW : 2≤W) (hEven : Even B) : OrdinaryResponse.Geometry B (O n q D W) b.start where
  ys := parameter n q D W B
  a := b.a
  mu := programScale (macros n q D) W
  parent := blockParent b
  even := hEven
  unit_a := (b.ordinaryGeometry hW hEven).unit_a
  unit_y := (b.ordinaryGeometry hW hEven).unit_y
  mu_pos := (b.ordinaryGeometry hW hEven).mu_pos
  mu_le := (b.ordinaryGeometry hW hEven).mu_le
  clone := (b.ordinaryGeometry hW hEven).clone
  sep := (b.ordinaryGeometry hW hEven).sep
  left := (b.ordinaryGeometry hW hEven).left
  right := (b.ordinaryGeometry hW hEven).right

def blockRankParameters {n q D W B : ℕ} (left right : Block n q D W B)
    (hW : 2≤W) (hab : left.a<right.a) (ell : Fin (W-1)) : RankSoftRows.Parameters where
  a := left.a
  b := right.a
  tau := cloneScale (macros n q D) W B
  w := W
  mu := programScale (macros n q D) W
  ell := ell.val
  ordered := hab
  width := (left.rankParameters right hW hab ell).width
  mu_pos := (left.rankParameters right hW hab ell).mu_pos
  mu_small := (left.rankParameters right hW hab ell).mu_small
  tau_pos := (left.rankParameters right hW hab ell).tau_pos
  tau_small := (left.rankParameters right hW hab ell).tau_small
  box_a := (left.rankParameters right hW hab ell).box_a
  box_b := (left.rankParameters right hW hab ell).box_b
  gap_lo := (left.rankParameters right hW hab ell).gap_lo
  gap_hi := (left.rankParameters right hW hab ell).gap_hi

def blockLeft {n q D W B : ℕ} (left right : Block n q D W B)
    (hW : 2≤W) (hab : left.a<right.a) (ell : Fin (W-1)) :
    RankSoftRows.LeftGeometry B (O n q D W) (left.start+W) where
  toParameters := blockRankParameters left right hW hab ell
  ys := parameter n q D W B
  parent := blockParent left
  unit_y := (left.leftGeometry right hW hab ell).unit_y
  parent_clone := (left.leftGeometry right hW hab ell).parent_clone
  parent_index := (left.leftGeometry right hW hab ell).parent_index
  nonparent_sep := (left.leftGeometry right hW hab ell).nonparent_sep
  lower_index := (left.leftGeometry right hW hab ell).lower_index
  upper_index := (left.leftGeometry right hW hab ell).upper_index

def blockRight {n q D W B : ℕ} (left right : Block n q D W B)
    (hW : 2≤W) (hab : left.a<right.a) (ell : Fin (W-1)) :
    RankSoftRows.RightGeometry B (O n q D W) right.start where
  toParameters := blockRankParameters left right hW hab ell
  ys := parameter n q D W B
  parent := blockParent right
  unit_y := (left.rightGeometry right hW hab ell).unit_y
  parent_clone := (left.rightGeometry right hW hab ell).parent_clone
  parent_index := (left.rightGeometry right hW hab ell).parent_index
  nonparent_sep := (left.rightGeometry right hW hab ell).nonparent_sep
  lower_index := (left.rightGeometry right hW hab ell).lower_index
  upper_index := (left.rightGeometry right hW hab ell).upper_index

/-- Executable construction of all the geometry data from the input
permutation and parameters. Geometric facts occur only in erased fields. -/
def geometries (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) : Geometries (n*q) (W-1) B (O n q D W) where
  ys := parameter n q D W B
  ordinaryLeft j := ⟨_,blockOrdinary (earlyBlock n q D W B hW j) hW hEven⟩
  ordinaryRight j := ⟨_,blockOrdinary (lateBlock n q D W B hW (latePhysical pi j)) hW hEven⟩
  rankLeft j ell := ⟨_,blockLeft (earlyBlock n q D W B hW j)
    (lateBlock n q D W B hW (latePhysical pi j)) hW
    (early_late_order n q D W B hW j (latePhysical pi j)) ell⟩
  rankRight j ell := ⟨_,blockRight (earlyBlock n q D W B hW j)
    (lateBlock n q D W B hW (latePhysical pi j)) hW
    (early_late_order n q D W B hW j (latePhysical pi j)) ell⟩
  ys_ol := fun _ => rfl
  ys_or := fun _ => rfl
  ys_rl := fun _ _ => rfl
  ys_rr := fun _ _ => rfl

theorem geometries_eq (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) :
    geometries n q D W B hW hEven pi=ProgramGeometry.geometries n q D W B hW hEven pi := rfl

/-- Evaluate the four coordinate families directly from a geometry package;
this avoids the old `noncomputable` wrappers around left/right rank points. -/
def prototypeTable {S gaps B O : ℕ} (g : Geometries S gaps B O) : Prototypes S gaps where
  ordinaryLeft j := ordinary (g.ordinaryLeft j).2.a (g.ordinaryLeft j).2.mu
  ordinaryRight j := ordinary (g.ordinaryRight j).2.a (g.ordinaryRight j).2.mu
  rankLeft j ell := leftRank (g.rankLeft j ell).2.a (g.rankLeft j ell).2.b
    (g.rankLeft j ell).2.tau (g.rankLeft j ell).2.w (g.rankLeft j ell).2.mu (g.rankLeft j ell).2.ell
  rankRight j ell := rightRank (g.rankRight j ell).2.a (g.rankRight j ell).2.b
    (g.rankRight j ell).2.tau (g.rankRight j ell).2.w (g.rankRight j ell).2.mu (g.rankRight j ell).2.ell

theorem prototypeTable_eq {S gaps B O : ℕ} (g : Geometries S gaps B O) :
    prototypeTable g=g.prototypes := rfl

def prototypes (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) : Finset Point :=
  Finset.univ.image (prototype d (prototypeTable (geometries n q D W B hW hEven pi)))

theorem prototypes_eq (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    prototypes n q D W B hW hEven pi d=ProgramPlacement.prototypes n q D W B hW hEven pi d := rfl

#print axioms macros_eq
#print axioms macroSpacing_eq
#print axioms programScale_eq
#print axioms cloneScale_eq
#print axioms parameter_eq
#print axioms fixedBase_eq
#print axioms geometries_eq
#print axioms prototypeTable_eq
#print axioms prototypes_eq

end Q4.Candidate.ComputedGeometry
