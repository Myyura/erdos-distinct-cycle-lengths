import Q4.Candidate.ConstructionBitRecipeFieldsIndices

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.EncodedReduction Q4.Candidate.OriginalVertexLayout
open Q4.Candidate.ProposedPalette

/-- Testing a physical point against a source block computes the actual
forward partner. Scanning all source labels implements the inverse lookup. -/
def siteTest (ws : List Word) (n q S W D j : ℕ) (y width : Word) : Run (Bool×Bool) :=
  let s := blockStartsRun ws n q S W D j
  let a := inBlockRun s.result.1 width y
  let b := inBlockRun s.result.2 width y
  ⟨(a.result,b.result),s.steps+a.steps+b.steps+3⟩

def scanSites {S : ℕ} (test : Fin S→Run (Bool×Bool)) : List (Fin S)→Run (Site S)
  | [] => ⟨.dummy,1⟩
  | j::js =>
    let t := test j
    if t.result.1 then ⟨.early j,t.steps+2⟩
    else if t.result.2 then ⟨.late j,t.steps+3⟩
    else let r := scanSites test js; ⟨r.result,t.steps+r.steps+3⟩

theorem scanSites_correct {S : ℕ} (test : Fin S→Run (Bool×Bool)) (xs : List (Fin S)) (v : Site S)
    (ht : ∀j∈xs,((test j).result.1=true ↔ v=.early j) ∧ ((test j).result.2=true ↔ v=.late j))
    (hc : ∀j,v=.early j ∨ v=.late j → j∈xs) : (scanSites test xs).result=v := by
  induction xs with
  | nil =>
    cases v with
    | dummy => rfl
    | early j => have h := hc j (Or.inl rfl); simp at h
    | late j => have h := hc j (Or.inr rfl); simp at h
  | cons j js ih =>
    dsimp only [scanSites]
    split_ifs with he hl
    · exact ((ht j (by simp)).1.mp he).symm
    · exact ((ht j (by simp)).2.mp hl).symm
    · apply ih (fun k hk => ht k (by simp [hk]))
      intro k hk
      have hm := hc k hk
      rcases List.mem_cons.mp hm with h | h
      · subst k
        rcases hk with hk | hk
        · exact (he ((ht j (by simp)).1.mpr hk)).elim
        · exact (hl ((ht j (by simp)).2.mpr hk)).elim
      · exact h

theorem scanSites_steps {S : ℕ} (test : Fin S→Run (Bool×Bool)) (xs : List (Fin S)) (K : ℕ)
    (ht : ∀j∈xs,(test j).steps≤K) : (scanSites test xs).steps≤xs.length*(K+3)+1 := by
  induction xs with
  | nil => simp [scanSites]
  | cons j js ih =>
    have hh := ht j (by simp)
    have hl := ih (fun k hk => ht k (by simp [hk]))
    dsimp only [scanSites]
    split_ifs <;> simp only [List.length_cons] <;> nlinarith

def siteAt (ws : List Word) (n q S W D y : ℕ) : Run (Site S) :=
  let yw := unaryWord y
  let ww := unaryWord W
  let indices := finRangeRun S
  let r := scanSites (fun j : Fin S => siteTest ws n q S W D j.val yw.result ww.result) indices.result
  ⟨r.result,yw.steps+ww.steps+r.steps+indices.steps+3⟩

theorem siteAt_correct (x : PermutationInput) (q W D : ℕ) (hq : 0<q) (hW : 0<W)
    (y : Fin ((x.n*q)*W+D+(x.n*q)*W)) :
    (siteAt (sourceWords x).result x.n q (x.n*q) W D y.val).result=
      indexedSite (x.n*q) W D hW (sitePermutation x.permutation) y := by
  simp only [siteAt,finRangeRun_result]
  apply scanSites_correct
  · intro j _
    have h := blockStartsRun_source x q W D hq j
    have hf := indexed_fibers (x.n*q) W D hW (sitePermutation x.permutation) j
    constructor
    · simp only [siteTest,inBlockRun_correct,h.1,unaryWord_value]
      exact (hf.early y).symm
    · simp only [siteTest,inBlockRun_correct,h.2,unaryWord_value]
      simpa only [sitePermutation,Equiv.symm_symm] using (hf.late y).symm
  · intro j _
    exact List.mem_finRange j

def sitesRun (ws : List Word) (n q S W D O : ℕ) : Run (List (Site S)) :=
  let indices := finRangeRun O
  let r := mapList (fun y : Fin O => siteAt ws n q S W D y.val) indices.result
  ⟨r.result,r.steps+indices.steps+1⟩

def sourceSitesRun (x : PermutationInput) (q S W D O : ℕ) : Run (List (Site S)) :=
  let ws := sourceWords x
  let r := sitesRun ws.result x.n q S W D O
  ⟨r.result,ws.steps+r.steps+1⟩

theorem sourceSitesRun_result (x : PermutationInput) (q W D : ℕ) (hq : 0<q) (hW : 0<W) :
    (sourceSitesRun x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W)).result=
      (List.finRange ((x.n*q)*W+D+(x.n*q)*W)).map (indexedSite (x.n*q) W D hW (sitePermutation x.permutation)) := by
  simp only [sourceSitesRun,sitesRun,finRangeRun_result,mapList_result,siteAt_correct x q W D hq hW]

theorem sourceSitesRun_realizes (x : PermutationInput) (q W D : ℕ) (hq : 0<q) (hW : 0<W) :
    SitesRealize (sourceSitesRun x q (x.n*q) W D ((x.n*q)*W+D+(x.n*q)*W)).result
      (indexedSite (x.n*q) W D hW (sitePermutation x.permutation)) := by
  intro i
  simp [sourceSitesRun_result x q W D hq hW,i.isLt]

theorem sitesRun_length (ws : List Word) (n q S W D O : ℕ) :
    (sitesRun ws n q S W D O).result.length=O := by simp [sitesRun,finRangeRun_result]

def siteTestBudget (N : ℕ) : ℕ := blockStartsBudget N+200*(5*(N+1)+1)+3
theorem siteTest_steps (ws : List Word) (n q S W D j N : ℕ) (y width : Word)
    (hn : n≤N) (hq : q≤N) (hS : S≤N) (hW : W≤N) (hD : D≤N) (hj : j≤N)
    (hlen : ws.length≤N) (hws : ∀w∈ws,w.length≤N+1)
    (hy : y.length≤N+1) (hw : width.length≤N+1) :
    (siteTest ws n q S W D j y width).steps≤siteTestBudget N := by
  have h := blockStartsRun_resources ws n q S W D j N hn hq hS hW hD hj hlen hws
  have hy' : y.length≤5*(N+1) := by omega
  have hw' : width.length≤5*(N+1) := by omega
  have ha := inBlockRun_steps (blockStartsRun ws n q S W D j).result.1 width y (5*(N+1)) h.1 hw' hy'
  have hb := inBlockRun_steps (blockStartsRun ws n q S W D j).result.2 width y (5*(N+1)) h.2.1 hw' hy'
  dsimp only [siteTest,siteTestBudget]
  omega

def siteAtBudget (N : ℕ) : ℕ := 63*(N+1)^2+N*(siteTestBudget N+3)+4
theorem siteAt_steps (ws : List Word) (n q S W D y N : ℕ)
    (hn : n≤N) (hq : q≤N) (hS : S≤N) (hW : W≤N) (hD : D≤N) (hy : y≤N)
    (hlen : ws.length≤N) (hws : ∀w∈ws,w.length≤N+1) :
    (siteAt ws n q S W D y).steps≤siteAtBudget N := by
  have yw : (unaryWord y).result.length≤N+1 := (unaryWord_length y).trans (by omega)
  have ww : (unaryWord W).result.length≤N+1 := (unaryWord_length W).trans (by omega)
  have hr := scanSites_steps (fun j : Fin S => siteTest ws n q S W D j.val (unaryWord y).result (unaryWord W).result)
    (List.finRange S) (siteTestBudget N)
    (fun j _ => siteTest_steps ws n q S W D j.val N _ _ hn hq hS hW hD (j.isLt.le.trans hS) hlen hws yw ww)
  simp only [List.length_finRange] at hr
  have hr' := hr.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) 1)
  have cy : (unaryWord y).steps≤30*(N+1)^2 := (unaryWord_steps y).trans (by gcongr)
  have cw : (unaryWord W).steps≤30*(N+1)^2 := (unaryWord_steps W).trans (by gcongr)
  have hi : (finRangeRun S).steps≤3*(N+1)^2 := (finRangeRun_steps S).trans (by gcongr)
  simp only [siteAt,siteAtBudget,finRangeRun_result]
  omega

def sitesBudget (N : ℕ) : ℕ := N*(siteAtBudget N+1)+3*(N+1)^2+2
theorem sitesRun_steps (ws : List Word) (n q S W D O N : ℕ)
    (hn : n≤N) (hq : q≤N) (hS : S≤N) (hW : W≤N) (hD : D≤N) (hO : O≤N)
    (hlen : ws.length≤N) (hws : ∀w∈ws,w.length≤N+1) :
    (sitesRun ws n q S W D O).steps≤sitesBudget N := by
  have hm := mapList_steps (fun y : Fin O => siteAt ws n q S W D y.val) (List.finRange O) (siteAtBudget N)
    (fun y _ => siteAt_steps ws n q S W D y.val N hn hq hS hW hD (y.isLt.le.trans hO) hlen hws)
  simp only [List.length_finRange] at hm
  have hm' := hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hO) 1)
  have hi : (finRangeRun O).steps≤3*(N+1)^2 := (finRangeRun_steps O).trans (by gcongr)
  simp only [sitesRun,sitesBudget,finRangeRun_result]
  omega

theorem sourceSitesRun_steps (x : PermutationInput) (q S W D O N : ℕ)
    (hn : x.n≤N) (hq : q≤N) (hS : S≤N) (hW : W≤N) (hD : D≤N) (hO : O≤N) :
    (sourceSitesRun x q S W D O).steps≤N*(30*(N+1)^2+2)+sitesBudget N+2 := by
  have hs := sitesRun_steps (sourceWords x).result x.n q S W D O N hn hq hS hW hD hO
    (by rw [sourceWords_length]; exact hn) (fun w hw => (sourceWords_width x w hw).trans (by omega))
  have hw := sourceWords_steps x
  have hw' : (sourceWords x).steps≤N*(30*(N+1)^2+2)+1 := hw.trans (by gcongr)
  dsimp only [sourceSitesRun]
  omega

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.siteAt_correct
#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceSitesRun_realizes
#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceSitesRun_steps
