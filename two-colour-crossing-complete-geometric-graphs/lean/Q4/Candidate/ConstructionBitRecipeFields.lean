import Q4.Candidate.ConstructionBitBaselinePolynomial
import Q4.Candidate.ConstructionBitRecipeArithmetic
import Q4.Candidate.RecipeFieldBridge

/-! Actual response fields of explicit raw prototype points. The four recipe
weight families use these scans, rather than supplied native integer fields. -/
namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.ProposedPalette
open scoped BigOperators

def emptyPoints : Fin 0→Point := Fin.elim0

theorem properCross_reverse_second (a b c d : Point) :
    ProperCross a b c d ↔ ProperCross a b d c :=
  (properCross_swap_edges a b c d).trans
    ((properCross_reverse_first c d a b).trans (properCross_swap_edges d c a b))

def rowFieldRun (s : PointStore) (B O : ℕ) (p : RawPoint) (k : Fin B) : Run SignedWord :=
  let f := pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl k))
  charge (pointFieldRun s B O p f.result) f.steps

theorem rowFieldRun_decode {B O : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint) (k : Fin B)
    (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    (rowFieldRun s B O p k).result.decode=ComputedRecipe.pointField ys p.decode k := by
  simp only [rowFieldRun,charge_decode,pointFieldRun_decode s B O p _ hp (hv _) hv]
  dsimp only [PointStore.Realizes] at hr
  simp only [hr,point,tag,ConvexSeparation.Vertex.point,ComputedRecipe.pointField,
    Fintype.sum_prod_type,properCross_reverse_second]
  rw [Finset.sum_comm]
  rfl

def rowBudget (N L : ℕ) : ℕ := fieldBudget N L+N+2
theorem rowFieldRun_resources {B O : ℕ} (s : PointStore) (p : RawPoint) (k : Fin B)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    Bounded (rowFieldRun s B O p k) (rowBudget N L) := by
  have hf := pointRead_steps s (Sum.inr (Sum.inl k) : Vertex O B 0)
  exact (charge_bounded
    (pointFieldRun_resources s B O p _ N L hB hO hs hL hp (hv _) wp (hw _) hv hw)
    (T:=N+1) (hf.trans (by omega))).mono (by dsimp [rowBudget]; omega)

def responseRun (s : PointStore) (B O : ℕ) (p : RawPoint) (k : Fin B) : Run Bool :=
  let f := rowFieldRun s B O p k
  let c := signedCompare f.result signedZero
  ⟨c.result.1,f.steps+c.steps+2⟩

theorem responseRun_correct {B O : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint) (k : Fin B)
    (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    (responseRun s B O p k).result=ComputedRecipe.response ys p.decode k := by
  apply Bool.eq_iff_iff.mpr
  have hc := (signedCompare_correct (rowFieldRun s B O p k).result signedZero).1
  simpa only [responseRun,ComputedRecipe.response,decide_eq_true_eq,
    rowFieldRun_decode s ys p k hp hv hr,signedZero_decode] using hc

def responseBudget (N L : ℕ) : ℕ := 100*(rowBudget N L+1)
theorem responseRun_steps {B O : ℕ} (s : PointStore) (p : RawPoint) (k : Fin B)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    (responseRun s B O p k).steps≤responseBudget N L := by
  have hf := rowFieldRun_resources s p k N L hB hO hs hL hp wp hv hw
  have hc := signedCompare_steps (rowFieldRun s B O p k).result signedZero
  have hz : signedZero.width=0 := rfl
  rw [hz] at hc
  dsimp only [responseRun,responseBudget]
  nlinarith [hf.1,hf.2]

def weightRun (s : PointStore) (B O : ℕ) (p : RawPoint) : Run SignedWord :=
  sumInt B (fun k =>
    let r := responseRun s B O p k
    ⟨spinWord r.result,r.steps+2⟩)

theorem weightRun_decode {B O : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint)
    (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    (weightRun s B O p).result.decode=ComputedRecipe.totalWeight (B:=B) ys p.decode := by
  simp only [weightRun,sumInt_decode,spinWord_decode,responseRun_correct s ys p _ hp hv hr,
    ComputedRecipe.totalWeight,Q4.JointProbe.spin]

def weightBudget (N L : ℕ) : ℕ := loopBudget N (responseBudget N L+2)
theorem weightRun_resources {B O : ℕ} (s : PointStore) (p : RawPoint)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    Bounded (weightRun s B O p) (weightBudget N L) := by
  apply (sumInt_bounded B (responseBudget N L+2) _ ?_).mono (loopBudget_mono hB (le_refl _))
  intro k
  constructor
  · dsimp only; rw [spinWord_width]; omega
  · have h := responseRun_steps s p k N L hB hO hs hL hp wp hv hw
    dsimp only; omega

def signedWeightRun (s : PointStore) (B O : ℕ) (p : RawPoint) (negative : Bool) : Run SignedWord :=
  let r := weightRun s B O p
  ⟨if negative then negWord r.result else r.result,r.steps+1⟩

def rankWeightRun (s : PointStore) (B O : ℕ) (p : RawPoint) (negative : Bool) : Run Word :=
  let w := signedWeightRun s B O p negative
  let n := ConstructionBitRecipe.naturalPart w.result
  ⟨n.result,w.steps+n.steps+1⟩

theorem rankWeightRun_value {B O : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint) (negative : Bool)
    (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    value (rankWeightRun s B O p negative).result=
      (if negative then -ComputedRecipe.totalWeight (B:=B) ys p.decode
        else ComputedRecipe.totalWeight (B:=B) ys p.decode).toNat := by
  simp only [rankWeightRun,ConstructionBitRecipe.naturalPart_value,signedWeightRun]
  split_ifs <;> simp only [negWord_decode,weightRun_decode s ys p hp hv hr]

def rankWeightBudget (N L : ℕ) : ℕ := 100*(weightBudget N L+1)
theorem rankWeightRun_resources {B O : ℕ} (s : PointStore) (p : RawPoint) (negative : Bool)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    (rankWeightRun s B O p negative).result.length≤rankWeightBudget N L ∧
    (rankWeightRun s B O p negative).steps≤rankWeightBudget N L := by
  have hf := weightRun_resources s p N L hB hO hs hL hp wp hv hw
  have hh : (signedWeightRun s B O p negative).result.width≤weightBudget N L := by
    dsimp only [signedWeightRun]
    split_ifs <;> simpa only [negWord_width] using hf.1
  have hl := ConstructionBitRecipe.naturalPart_length (signedWeightRun s B O p negative).result
  have ht := ConstructionBitRecipe.naturalPart_steps (signedWeightRun s B O p negative).result
  dsimp only [rankWeightRun,rankWeightBudget]
  constructor
  · nlinarith
  · have hs' : (signedWeightRun s B O p negative).steps≤weightBudget N L+1 := Nat.add_le_add_right hf.2 1
    nlinarith

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.rowFieldRun_decode
#print axioms Q4.Candidate.ConstructionBitRecipeFields.weightRun_resources
#print axioms Q4.Candidate.ConstructionBitRecipeFields.rankWeightRun_value
#print axioms Q4.Candidate.ConstructionBitRecipeFields.rankWeightRun_resources
