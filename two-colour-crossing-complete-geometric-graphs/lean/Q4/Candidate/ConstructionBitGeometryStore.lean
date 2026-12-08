import Q4.Candidate.ConstructionBitGeometryResources

/-! The executed base table with its original/frame boundary retained. -/
namespace Q4.Candidate.ConstructionBitGeometry
set_option maxRecDepth 4096
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProgramGeometry

def baseParts (S D W B : ℕ) (tau : RawRat) : Run (List RawPoint × List RawPoint) :=
  let count := originalCount S D W
  let oi := finRangeRun count.result
  let bi := finRangeRun B
  let os := mapRun (fun i => originalPoint S D W tau i.val) oi.result
  let bs := mapRun (fun i => framePoint B i.val) bi.result
  ⟨(os.result,bs.result),count.steps+oi.steps+bi.steps+os.steps+bs.steps+6⟩

private theorem indexed_map_congr {α : Type*} (f : ℕ → α) {a b : ℕ} (h : a=b) :
    (List.finRange a).map (fun i => f i.val)=(List.finRange b).map (fun i => f i.val) := by
  subst b
  rfl

theorem baseParts_result (S D W B : ℕ) (tau : RawRat) :
    (baseParts S D W B tau).result=
      ((List.finRange (S*W+D+S*W)).map (fun i => (originalPoint S D W tau i.val).result),
       (List.finRange B).map (fun i => (framePoint B i.val).result)) := by
  simp only [baseParts,mapRun_result,finRangeRun_result]
  apply Prod.ext
  · exact indexed_map_congr (fun i => (originalPoint S D W tau i).result) (originalCount_result S D W)
  · rfl

theorem baseParts_append (S D W B : ℕ) (tau : RawRat) :
    (baseParts S D W B tau).result.1++(baseParts S D W B tau).result.2=(base S D W B tau).result := by
  rw [baseParts_result,base_result]

theorem baseParts_lengths (S D W B : ℕ) (tau : RawRat) :
    (baseParts S D W B tau).result.1.length=S*W+D+S*W ∧
    (baseParts S D W B tau).result.2.length=B := by simp [baseParts_result]

theorem baseParts_valid (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    (∀p∈(baseParts S D W B tau).result.1,p.Valid) ∧
    (∀p∈(baseParts S D W B tau).result.2,p.Valid) := by
  have h := base_valid S D W B tau ht
  rw [←baseParts_append] at h
  exact ⟨fun p hp => h p (List.mem_append_left _ hp),fun p hp => h p (List.mem_append_right _ hp)⟩

theorem baseParts_width (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    (∀p∈(baseParts S D W B tau).result.1,p.width≤pointWidth (baseInputWidth S D W B tau)) ∧
    (∀p∈(baseParts S D W B tau).result.2,p.width≤pointWidth (baseInputWidth S D W B tau)) := by
  have h := base_width S D W B tau ht
  rw [←baseParts_append] at h
  exact ⟨fun p hp => h p (List.mem_append_left _ hp),fun p hp => h p (List.mem_append_right _ hp)⟩

theorem baseParts_steps (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    (baseParts S D W B tau).steps≤baseBudget S D W B (baseInputWidth S D W B tau) := by
  apply le_trans (b := (base S D W B tau).steps) _ (base_steps S D W B tau ht)
  dsimp only [baseParts,base]
  omega

theorem baseParts_decode (n q D W B : ℕ) (tau : RawRat) (ht : tau.Valid) (hW : 0<W)
    (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B) :
    (baseParts (n*q) D W B tau).result.1.map RawPoint.decode=
      (List.finRange (O n q D W)).map (fun i => original (Q4.Candidate.ComputedGeometry.parameter n q D W B i)) ∧
    (baseParts (n*q) D W B tau).result.2.map RawPoint.decode=
      (List.finRange B).map (fun i => frame (Q4.Candidate.DoubleCapGrid.frameParameter B i)) := by
  simp only [baseParts_result,List.map_map,Function.comp_def]
  constructor
  · exact List.map_congr_left (fun i _ => originalPoint_decode n q D W B tau ht hW htau i)
  · exact List.map_congr_left (fun i _ => framePoint_decode B i)

theorem base_nodup (n q D W B : ℕ) (tau : RawRat) (ht : tau.Valid) (hW : 2≤W)
    (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B) :
    ((base (n*q) D W B tau).result.map RawPoint.decode).Nodup := by
  apply List.nodup_iff_length_dedup_eq.mpr
  change ((base (n*q) D W B tau).result.map RawPoint.decode).toFinset.card=_
  rw [base_decode n q D W B tau ht (by omega) htau,Q4.Candidate.ComputedGeometry.fixedBase_eq,
    Q4.Candidate.OriginalVertexLayout.fixedBase_card n q D W B hW,List.length_map,base_length]

#print axioms baseParts_result
#print axioms baseParts_append
#print axioms baseParts_lengths
#print axioms baseParts_valid
#print axioms baseParts_width
#print axioms baseParts_steps
#print axioms baseParts_decode
#print axioms base_nodup
end Q4.Candidate.ConstructionBitGeometry
