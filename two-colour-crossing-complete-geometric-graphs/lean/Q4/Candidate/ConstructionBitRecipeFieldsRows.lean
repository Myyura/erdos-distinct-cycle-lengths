import Q4.Candidate.ConstructionBitRecipeFieldsOrdinary
import Q4.Candidate.ConstructionBitRecipeFieldsPalette
import Q4.Candidate.ConstructionBitRecipeRows

set_option maxHeartbeats 2000000

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation
open Q4.Candidate.ProposedPalette Q4.Candidate.DoubleCapGrid

/-- Explicit prototype coordinates and three explicit original-edge indices.
No response weight, beta, or slope is present in this input. -/
structure RowInput (O : ℕ) where
  ordinaryLeft : RawPoint
  ordinaryRight : RawPoint
  rankLeft : List RawPoint
  rankRight : List RawPoint
  reference : Inner O
  nextLeft : Inner O
  nextRight : Inner O

def RowInput.Valid {O : ℕ} (r : RowInput O) : Prop :=
  r.ordinaryLeft.Valid ∧ r.ordinaryRight.Valid ∧
  (∀p∈r.rankLeft,p.Valid) ∧ (∀p∈r.rankRight,p.Valid)
def RowInput.Width {O : ℕ} (r : RowInput O) (L : ℕ) : Prop :=
  r.ordinaryLeft.width≤L ∧ r.ordinaryRight.width≤L ∧
  (∀p∈r.rankLeft,p.width≤L) ∧ (∀p∈r.rankRight,p.width≤L)

theorem originals_valid {O B : ℕ} (s : PointStore) (h : s.Valid (O:=O) (B:=B) (P:=0)) :
    s.Valid (O:=O) (B:=0) (P:=0) := by
  intro v
  rcases v with i | (i | i)
  · exact h (.inl i)
  · exact Fin.elim0 i
  · exact Fin.elim0 i
theorem originals_width {O B : ℕ} (s : PointStore) (L : ℕ) (h : s.Width (O:=O) (B:=B) (P:=0) L) :
    s.Width (O:=O) (B:=0) (P:=0) L := by
  intro v
  rcases v with i | (i | i)
  · exact h (.inl i)
  · exact Fin.elim0 i
  · exact Fin.elim0 i
theorem originals_realize {O B : ℕ} (s : PointStore) (ys : Fin O→ℚ)
    (h : s.Realizes ys (frameParameter B) emptyPoints) : s.Realizes ys Fin.elim0 emptyPoints := by
  intro v
  rcases v with i | (i | i)
  · exact h (.inl i)
  · exact Fin.elim0 i
  · exact Fin.elim0 i

def rowFieldsRun {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ) (r : RowInput O) : Run FieldRow :=
  let beta := paletteFieldRun s sites r.reference
  let l := paletteFieldRun s sites r.nextLeft
  let h := paletteFieldRun s sites r.nextRight
  let sl := slopeRun beta.result l.result
  let sr := slopeRun beta.result h.result
  let al := ordinaryWeightRun s B O r.ordinaryLeft r.reference.val.1 r.reference.val.2 false
  let ar := ordinaryWeightRun s B O r.ordinaryRight r.reference.val.2 r.reference.val.1 true
  let wl := mapList (fun p => rankWeightRun s B O p false) r.rankLeft
  let wr := mapList (fun p => rankWeightRun s B O p true) r.rankRight
  ⟨⟨beta.result,al.result,ar.result,sl.result,sr.result,wl.result,wr.result⟩,
    beta.steps+l.steps+h.steps+sl.steps+sr.steps+al.steps+ar.steps+wl.steps+wr.steps+10⟩

theorem rowFieldsRun_lengths {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ) (r : RowInput O) :
    (rowFieldsRun s sites B r).result.weightsLeft.length=r.rankLeft.length ∧
    (rowFieldsRun s sites B r).result.weightsRight.length=r.rankRight.length := by
  simp [rowFieldsRun]

def rowFieldsBudget (N L : ℕ) : ℕ :=
  1000*(N+1)*(paletteFieldBudget N L+coefficientBudget N L+rankWeightBudget N L+1)

theorem rowFieldsRun_resources {O B S : ℕ} (s : PointStore) (sites : List (Site S)) (r : RowInput O)
    (N L : ℕ) (hO : O≤N) (hB : B≤N) (hS : S≤N) (hs : s.length≤N) (ht : sites.length≤N)
    (hl : r.rankLeft.length≤N) (hr : r.rankRight.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L)
    (rv : r.Valid) (rw : r.Width L) :
    FieldsBound (rowFieldsBudget N L) (rowFieldsRun s sites B r).result ∧
    (rowFieldsRun s sites B r).steps≤rowFieldsBudget N L := by
  have hvo := originals_valid s hv
  have hwo := originals_width s L hw
  have hb := paletteFieldRun_resources s sites r.reference N L hO hS hs ht hL hvo hwo
  have hpl := paletteFieldRun_resources s sites r.nextLeft N L hO hS hs ht hL hvo hwo
  have hpr := paletteFieldRun_resources s sites r.nextRight N L hO hS hs ht hL hvo hwo
  have hsl := slopeRun_resources (paletteFieldRun s sites r.reference).result (paletteFieldRun s sites r.nextLeft).result
    (paletteFieldBudget N L) hb.1 hpl.1
  have hsr := slopeRun_resources (paletteFieldRun s sites r.reference).result (paletteFieldRun s sites r.nextRight).result
    (paletteFieldBudget N L) hb.1 hpr.1
  have hal := ordinaryWeightRun_resources s r.ordinaryLeft r.reference.val.1 r.reference.val.2 false
    N L hB hO hs hL rv.1 rw.1 hv hw
  have har := ordinaryWeightRun_resources s r.ordinaryRight r.reference.val.2 r.reference.val.1 true
    N L hB hO hs hL rv.2.1 rw.2.1 hv hw
  have hwl (p : RawPoint) (hp : p∈r.rankLeft) := rankWeightRun_resources s p false N L hB hO hs hL
    (rv.2.2.1 p hp) (rw.2.2.1 p hp) hv hw
  have hwr (p : RawPoint) (hp : p∈r.rankRight) := rankWeightRun_resources s p true N L hB hO hs hL
    (rv.2.2.2 p hp) (rw.2.2.2 p hp) hv hw
  have hml := mapList_steps (fun p => rankWeightRun s B O p false) r.rankLeft (rankWeightBudget N L) (fun p hp => (hwl p hp).2)
  have hmr := mapList_steps (fun p => rankWeightRun s B O p true) r.rankRight (rankWeightBudget N L) (fun p hp => (hwr p hp).2)
  have hml' : (mapList (fun p => rankWeightRun s B O p false) r.rankLeft).steps≤N*(rankWeightBudget N L+1)+1 :=
    hml.trans (by gcongr)
  have hmr' : (mapList (fun p => rankWeightRun s B O p true) r.rankRight).steps≤N*(rankWeightBudget N L+1)+1 :=
    hmr.trans (by gcongr)
  constructor
  · dsimp only [FieldsBound,rowFieldsRun]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp [rowFieldsBudget]; nlinarith [hb.1]
    · dsimp [rowFieldsBudget]; nlinarith [hal.1]
    · dsimp [rowFieldsBudget]; nlinarith [har.1]
    · dsimp [rowFieldsBudget]; nlinarith [hsl.1]
    · dsimp [rowFieldsBudget]; nlinarith [hsr.1]
    · intro w hwm
      rw [mapList_result] at hwm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hwm
      have h := (hwl p hp).1
      dsimp [rowFieldsBudget]; nlinarith
    · intro w hwm
      rw [mapList_result] at hwm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hwm
      have h := (hwr p hp).1
      dsimp [rowFieldsBudget]; nlinarith
  · dsimp only [rowFieldsRun,rowFieldsBudget]
    nlinarith only [hb.2,hpl.2,hpr.2,hsl.2,hsr.2,hal.2,har.2,hml',hmr',Nat.zero_le N,Nat.zero_le (paletteFieldBudget N L),Nat.zero_le (coefficientBudget N L),Nat.zero_le (rankWeightBudget N L)]

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.rowFieldsRun_lengths
#print axioms Q4.Candidate.ConstructionBitRecipeFields.rowFieldsRun_resources
