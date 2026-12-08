import Q4.Candidate.ConstructionBitRecipeFieldsFrontend

set_option maxHeartbeats 2000000

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipe Q4.Candidate.EncodedReduction
open Q4.Candidate.OriginalVertexLayout

/-- A fixed polynomial expression bounding every counted operation after the
geometric header has been cached. The point-word width is the second argument. -/
def sourceFieldsBudget (N L : ℕ) : ℕ :=
  2*N*(N+3)+N+N*N+allRowsBudget N+N*(30*(N+1)^2+2)+sitesBudget N+fieldsBudget N L+30

/-- The field evaluator preserves each prototype row's two gap-list lengths.
This bound needs no externally supplied row-shape or resource hypothesis. -/
theorem sourceFieldsRun_row_lengths (x : PermutationInput) (q W D B : ℕ)
    (hq : 0<q) (hW : 2≤W) :
    ∀r∈(sourceFieldsRun x q W D B hq hW (header x q D W B).result).result.rows,
      r.weightsLeft.length≤W-1 ∧ r.weightsRight.length≤W-1 := by
  intro r hr
  rw [sourceFieldsRun_result] at hr
  change r∈(fieldsRun _ _ _ _).result at hr
  rw [fieldsRun_result] at hr
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
  rw [allRowsRun_result] at hrow
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
  have hp := header_rowRead_resources x q D W B (unaryWord j.val).result (j.val+1)
    (by omega) (unaryWord_length j.val)
  have hl := rowFieldsRun_lengths (baseStore (header x q D W B).result).result
    (sourceSitesRun x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W)).result B
    (sourceRowInputRun x (sourceWords x).result rfl q W D hq hW (header x q D W B).result j).result
  exact ⟨hl.1.trans_le hp.2.2.1,hl.2.trans_le hp.2.2.2.1⟩

theorem sourceFieldsRun_resources (x : PermutationInput) (q W D B : ℕ) (hq : 0<q) (hW : 2≤W)
    (N L : ℕ) (hn : x.n≤N) (hqn : q≤N) (hsn : x.n*q≤N) (hwn : W≤N) (hdn : D≤N)
    (hstore : (x.n*q)*W+D+(x.n*q)*W+B≤N) (hL : 1≤L)
    (hwidth : headerPointWidth x.n q D W B≤L) :
    let f := sourceFieldsRun x q W D B hq hW (header x q D W B).result
    f.result.A.width≤targetsBudget N ∧ f.result.T.width≤targetsBudget N ∧
    (∀r∈f.result.rows,FieldsBound (rowFieldsBudget N L) r) ∧
    f.result.rows.length=x.n*q ∧ f.steps≤sourceFieldsBudget N L := by
  have ho : (x.n*q)*W+D+(x.n*q)*W≤N := by omega
  have hb : B≤N := by omega
  have hs : (baseStore (header x q D W B).result).result.length≤N := by
    rw [(header_baseStore_lengths x q D W B).2.2]
    exact hstore
  have ht : (sourceSitesRun x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W)).result.length≤N := by
    change (sitesRun _ _ _ _ _ _ _).result.length≤N
    rw [sitesRun_length]
    exact ho
  have hr := allRowsRun_resources x q W D B hq hW N hn hqn hsn hwn hdn ho
  have hw : (baseStore (header x q D W B).result).result.Width
      (O:=(x.n*q)*W+D+(x.n*q)*W) (B:=B) (P:=0) L :=
    fun v => ((header_baseStore_resources x q D W B).2.2 v).trans hwidth
  have hrw (r) (hm : r∈(allRowsRun x q W D hq hW (header x q D W B).result).result) : r.Width L := by
    have hh := (hr.1 r hm).2.1
    exact ⟨hh.1.trans hwidth,hh.2.1.trans hwidth,
      fun p hp => (hh.2.2.1 p hp).trans hwidth,fun p hp => (hh.2.2.2 p hp).trans hwidth⟩
  have hrl (r) (hm : r∈(allRowsRun x q W D hq hW (header x q D W B).result).result) :
      r.rankLeft.length≤N ∧ r.rankRight.length≤N :=
    ⟨(hr.1 r hm).2.2.1.trans (by omega),(hr.1 r hm).2.2.2.trans (by omega)⟩
  have hf := completeFieldsRun_resources (baseStore (header x q D W B).result).result
    (sourceSitesRun x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W)).result
    (allRowsRun x q W D hq hW (header x q D W B).result).result N L ho hb hsn hs ht
    (by rw [allRowsRun_length]; exact hsn) hL (header_baseStore_resources x q D W B).2.1 hw
    (fun r hm => (hr.1 r hm).1) hrw hrl
  have hsite := sourceSitesRun_steps x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W) N
    hn hqn hsn hwn hdn ho
  have hu : (unaryMul x.n q).steps≤N*(N+3)+1 := by rw [unaryMul_steps]; gcongr
  have hc : (originalCount (x.n*q) D W).steps≤N*(N+3)+N+N*N+6 := by
    rw [originalCount_steps]
    gcongr
  dsimp only
  refine ⟨?_,?_,?_,sourceFieldsRun_length _ _ _ _ _ _ _ _,?_⟩
  · rw [sourceFieldsRun_result]
    exact hf.1
  · rw [sourceFieldsRun_result]
    exact hf.2.1
  · rw [sourceFieldsRun_result]
    exact hf.2.2.1
  · rw [sourceFieldsRun_steps_eq]
    change _+(4:ℕ)+_+6≤_
    dsimp only [sourceFieldsBudget]
    rw [show 2*N*(N+3)=N*(N+3)+N*(N+3) by ring]
    have hfr := hf.2.2.2.2
    have hrr := hr.2
    omega

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceFieldsRun_resources
#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceFieldsRun_row_lengths
