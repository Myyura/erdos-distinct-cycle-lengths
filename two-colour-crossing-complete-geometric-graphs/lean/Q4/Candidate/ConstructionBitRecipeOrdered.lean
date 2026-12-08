import Q4.Candidate.ConstructionBitRecipeCatalog

/-! The four families are emitted in exactly the public label order.
The already computed row table is reused by four finite scans. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.ProgramCount

abbrev DecodedKey := Family×ℕ×ℕ
abbrev CountData := ℕ×ℕ×List ℕ×List ℕ

def familyDir (f : Family) (j : ℕ) (r : CountData) : List DecodedKey :=
  match f with
  | .ordinaryLeft => List.replicate r.1 (f,j,0)
  | .ordinaryRight => List.replicate r.2.1 (f,j,0)
  | .rankLeft => (r.2.2.1.mapIdx (fun i n => ((f,j,i),n))).flatMap (fun g => List.replicate g.2 g.1)
  | .rankRight => (r.2.2.2.mapIdx (fun i n => ((f,j,i),n))).flatMap (fun g => List.replicate g.2 g.1)

def familyRowCatalog (f : Family) (site : Word) (r : CountRow) : Run (List Key) :=
  match f with
  | .ordinaryLeft => emit ⟨f,site,[]⟩ r.ordinaryLeft
  | .ordinaryRight => emit ⟨f,site,[]⟩ r.ordinaryRight
  | .rankLeft => let g := rankGroups f site [] r.rankLeft
                 let c := catalog g.result
                 ⟨c.result,g.steps+c.steps+1⟩
  | .rankRight => let g := rankGroups f site [] r.rankRight
                  let c := catalog g.result
                  ⟨c.result,g.steps+c.steps+1⟩

theorem mapIdx_map {α β γ : Type*} (xs : List α) (f : α→β) (g : ℕ→β→γ) :
    (xs.map f).mapIdx g=xs.mapIdx (fun i x => g i (f x)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem familyRowCatalog_decoded (f : Family) (site : Word) (r : CountRow) :
    (familyRowCatalog f site r).result.map Key.decode=familyDir f (value site) r.decode := by
  cases f <;> simp [familyRowCatalog,emit_result,Key.decode,value,catalog_decoded,rankGroups_decode,
    familyDir,CountRow.decode,mapIdx_map]

def familyCatalog (f : Family) (site : Word) : List CountRow → Run (List Key)
  | [] => ⟨[],1⟩
  | r::rs =>
    let here := familyRowCatalog f site r
    let next := add site [true]
    let rest := familyCatalog f next.result rs
    let joined := appendKeys here.result rest.result
    ⟨joined.result,here.steps+next.steps+rest.steps+joined.steps+3⟩

theorem familyCatalog_decoded (f : Family) (site : Word) (rs : List CountRow) :
    (familyCatalog f site rs).result.map Key.decode=
      ((rs.map CountRow.decode).mapIdx (fun i r => familyDir f (value site+i) r)).flatten := by
  induction rs generalizing site with
  | nil => rfl
  | cons r rs ih =>
    simp only [familyCatalog,appendKeys_result,List.map_append,familyRowCatalog_decoded,ih,
      List.map_cons,List.mapIdx_cons,List.flatten_cons,Nat.add_zero]
    congr 1
    congr 1
    congr 1
    funext i d
    have he : value (add site [true]).result+i=value site+(i+1) := by simp [add_value,value,bit]; omega
    rw [he]

def orderedCatalog (rs : List CountRow) : Run (List Key) :=
  let a := familyCatalog .ordinaryLeft [] rs
  let b := familyCatalog .ordinaryRight [] rs
  let c := familyCatalog .rankLeft [] rs
  let d := familyCatalog .rankRight [] rs
  let cd := appendKeys c.result d.result
  let bcd := appendKeys b.result cd.result
  let all := appendKeys a.result bcd.result
  ⟨all.result,a.steps+b.steps+c.steps+d.steps+cd.steps+bcd.steps+all.steps+7⟩

def orderedRecipeCatalog (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) : Run (List Key) :=
  let rows := rowsRun A T gaps [] fields
  let out := orderedCatalog rows.result
  ⟨out.result,rows.steps+out.steps+1⟩

def dataDir (f : Family) (rs : List CountData) : List DecodedKey :=
  (rs.mapIdx (fun i r => familyDir f i r)).flatten

theorem orderedCatalog_decoded (rs : List CountRow) :
    (orderedCatalog rs).result.map Key.decode=
      dataDir .ordinaryLeft (rs.map CountRow.decode)++dataDir .ordinaryRight (rs.map CountRow.decode)++
      dataDir .rankLeft (rs.map CountRow.decode)++dataDir .rankRight (rs.map CountRow.decode) := by
  simp [orderedCatalog,appendKeys_result,List.map_append,familyCatalog_decoded,value,dataDir,List.append_assoc]

def recipeData {S : ℕ} (d : Recipe S) (gaps : ℕ) (j : Fin S) : CountData :=
  (ordinaryLeft d j,ordinaryRight d j,(List.range gaps).map (ProgramCount.rankLeft d j),
    (List.range gaps).map (ProgramCount.rankRight d j))

theorem computedRows_data (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) :
    (rowsRun A T gaps [] fields).result.map CountRow.decode=
      List.ofFn (recipeData (fieldRecipe A T fields.get gaps) gaps) := by
  rw [rowsRun_values,mapIdx_ofFn]
  congr 1
  funext j
  exact rowRun_recipe A T fields.get gaps j (value []+j.val).bits (by simp [value_bits,value])

def labelKey {S : ℕ} {d : Recipe S} {gaps : ℕ} : Label d gaps → DecodedKey
  | .inl ⟨j,_⟩ => (.ordinaryLeft,j.val,0)
  | .inr (.inl ⟨j,_⟩) => (.ordinaryRight,j.val,0)
  | .inr (.inr (.inl ⟨j,g,_⟩)) => (.rankLeft,j.val,g.val)
  | .inr (.inr (.inr ⟨j,g,_⟩)) => (.rankRight,j.val,g.val)

theorem mapIdx_range {α : Type*} (n : ℕ) (f : ℕ→ℕ→α) :
    (List.range n).mapIdx f=(List.range n).map (fun i => f i i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem dataDir_ofFn {S : ℕ} (f : Family) (rs : Fin S→CountData) :
    dataDir f (List.ofFn rs)=(List.finRange S).flatMap (fun j => familyDir f j.val (rs j)) := by
  unfold dataDir
  rw [mapIdx_ofFn]
  simp only [List.length_ofFn,List.get_ofFn]
  rw [List.ofFn_eq_map]
  rfl

theorem rankDir_formula (f : Family) (j n : ℕ) (counts : ℕ→ℕ) :
    (((List.range n).map counts).mapIdx (fun i c => ((f,j,i),c))).flatMap (fun g => List.replicate g.2 g.1)=
      (List.finRange n).flatMap (fun i => List.replicate (counts i.val) (f,j,i.val)) := by
  rw [mapIdx_map,mapIdx_range]
  simp only [List.flatMap_map]
  have hm : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [←hm,List.flatMap_map]

theorem labels_decoded {S : ℕ} (d : Recipe S) (gaps : ℕ) :
    (ComputedRecipe.labels d gaps).map labelKey=
      dataDir .ordinaryLeft (List.ofFn (recipeData d gaps))++
      dataDir .ordinaryRight (List.ofFn (recipeData d gaps))++
      dataDir .rankLeft (List.ofFn (recipeData d gaps))++
      dataDir .rankRight (List.ofFn (recipeData d gaps)) := by
  simp only [dataDir_ofFn,familyDir,recipeData,rankDir_formula]
  simp [ComputedRecipe.labels,ComputedRecipe.sumList,ComputedRecipe.sigmaList,ComputedRecipe.rankLabels_eq,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,labelKey,List.map_const',List.append_assoc]
  simp [List.map_map,List.map_flatMap,Function.comp_def,ProgramCount.rankLeft,ProgramCount.rankRight,List.map_const']

theorem orderedRecipeCatalog_decoded (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) :
    (orderedRecipeCatalog A T gaps fields).result.map Key.decode=
      (ComputedRecipe.labels (fieldRecipe A T fields.get gaps) gaps).map labelKey := by
  rw [orderedRecipeCatalog,orderedCatalog_decoded,computedRows_data,labels_decoded]

theorem orderedRecipeCatalog_card (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) :
    (orderedRecipeCatalog A T gaps fields).result.length=
      Fintype.card (Label (fieldRecipe A T fields.get gaps) gaps) := by
  have hh := congrArg List.length (orderedRecipeCatalog_decoded A T gaps fields)
  simpa only [List.length_map,ComputedRecipe.labels_length] using hh

theorem emit_resources (k : Key) (w : Word) (K W : ℕ) (hk : k.width≤K) (hw : w.length≤W) :
    (∀x∈(emit k w).result,x.width≤K) ∧ (emit k w).result.length=value w ∧
    (emit k w).steps≤20*(value w+1)*(K+W+1) := by
  have hs := emit_steps k w
  refine ⟨?_,by rw [emit_result,List.length_replicate],?_⟩
  · intro x hx
    rw [emit_result] at hx
    exact (List.mem_replicate.mp hx).2 ▸ hk
  · have hh : value w*(k.width+10)≤value w*(K+10) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.zero_le (value w*K),Nat.zero_le (value w*W)]

theorem rankCatalog_resources (f : Family) (site : Word) (ws : List Word) (K W : ℕ)
    (hi : site.length+2*ws.length≤K) (hw : ∀w∈ws,w.length≤W) :
    (∀k∈(catalog (rankGroups f site [] ws).result).result,k.width≤K) ∧
    (catalog (rankGroups f site [] ws).result).result.length=(ws.map value).sum ∧
    (rankGroups f site [] ws).steps+(catalog (rankGroups f site [] ws).result).steps+1≤
      200*((ws.map value).sum+ws.length+1)*(K+W+1) := by
  have hg := rankGroups_resources f site [] ws K W (by simpa using hi) hw
  have hc := catalog_resources (rankGroups f site [] ws).result K W hg.1
  have ht : totalCopies (rankGroups f site [] ws).result=(ws.map value).sum := by
    simp only [totalCopies,rankGroups_counts]
  rw [ht,rankGroups_length] at hc
  refine ⟨hc.1,?_,?_⟩
  · rw [catalog_length,ht]
  · nlinarith [hg.2,hc.2,Nat.zero_le ((ws.map value).sum*K),Nat.zero_le ((ws.map value).sum*W),
      Nat.zero_le (ws.length*K),Nat.zero_le (ws.length*W)]

theorem familyRowCatalog_resources (f : Family) (site : Word) (r : CountRow) (K W : ℕ)
    (hi : site.length+2*(r.rankLeft.length+r.rankRight.length)≤K) (h : CountsBound W r) :
    (∀k∈(familyRowCatalog f site r).result,k.width≤K) ∧
    (familyRowCatalog f site r).result.length≤rowTotal r ∧
    (familyRowCatalog f site r).steps≤200*(rowTotal r+r.rankLeft.length+r.rankRight.length+3)*(K+W+1) := by
  have hL : value r.ordinaryLeft≤rowTotal r := by unfold rowTotal; omega
  have hR : value r.ordinaryRight≤rowTotal r := by unfold rowTotal; omega
  have hl : (r.rankLeft.map value).sum≤rowTotal r := by unfold rowTotal; omega
  have hr : (r.rankRight.map value).sum≤rowTotal r := by unfold rowTotal; omega
  cases f with
  | ordinaryLeft =>
    have hh := emit_resources ⟨.ordinaryLeft,site,[]⟩ r.ordinaryLeft K W (by simp [Key.width]; omega) h.1
    refine ⟨hh.1,hh.2.1.trans_le hL,hh.2.2.trans ?_⟩
    apply Nat.mul_le_mul_right
    nlinarith
  | ordinaryRight =>
    have hh := emit_resources ⟨.ordinaryRight,site,[]⟩ r.ordinaryRight K W (by simp [Key.width]; omega) h.2.1
    refine ⟨hh.1,hh.2.1.trans_le hR,hh.2.2.trans ?_⟩
    apply Nat.mul_le_mul_right
    nlinarith
  | rankLeft =>
    have hh := rankCatalog_resources .rankLeft site r.rankLeft K W (by omega) h.2.2.1
    refine ⟨hh.1,hh.2.1.trans_le hl,hh.2.2.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  | rankRight =>
    have hh := rankCatalog_resources .rankRight site r.rankRight K W (by omega) h.2.2.2
    refine ⟨hh.1,hh.2.1.trans_le hr,hh.2.2.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem familyCatalog_resources (f : Family) (site : Word) (rs : List CountRow) (G K W : ℕ)
    (hi : site.length+2*rs.length+2*G≤K)
    (h : ∀r∈rs,CountsBound W r ∧ r.rankLeft.length+r.rankRight.length≤G) :
    (∀k∈(familyCatalog f site rs).result,k.width≤K) ∧
    (familyCatalog f site rs).result.length≤totalRowCopies rs ∧
    (familyCatalog f site rs).steps≤1000*(totalRowCopies rs+rs.length*(G+4)+1)*(K+W+1) := by
  induction rs generalizing site with
  | nil => simp [familyCatalog,totalRowCopies]; omega
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrc := familyRowCatalog_resources f site r K W (by simp only [List.length_cons] at hi; omega) hr.1
    have hn := add_length site [true]
    have sn := add_steps site [true]
    simp only [List.length_cons,List.length_nil] at hn sn
    have hidx : (add site [true]).result.length+2*rs.length+2*G≤K := by
      simp only [List.length_cons] at hi; omega
    have ht := ih (add site [true]).result hidx (fun r hr => h r (by simp [hr]))
    have ha := appendKeys_steps (familyRowCatalog f site r).result
      (familyCatalog f (add site [true]).result rs).result K hrc.1
    have ha' := ha.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hrc.2.1) _)
    refine ⟨?_,?_,?_⟩
    · intro k hk
      simp only [familyCatalog,appendKeys_result,List.mem_append] at hk
      rcases hk with hk|hk
      · exact hrc.1 k hk
      · exact ht.1 k hk
    · simp only [familyCatalog,appendKeys_result,List.length_append,totalRowCopies,List.map_cons,List.sum_cons]
      exact Nat.add_le_add hrc.2.1 ht.2.1
    · have hhead : (familyRowCatalog f site r).steps≤200*(rowTotal r+G+3)*(K+W+1) :=
        hrc.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      simp only [familyCatalog,totalRowCopies,List.map_cons,List.sum_cons,List.length_cons]
      change _≤1000*(rowTotal r+totalRowCopies rs+(rs.length+1)*(G+4)+1)*(K+W+1)
      have hsite : site.length≤K := by simp only [List.length_cons] at hi; omega
      nlinarith [ht.2.2,Nat.zero_le (rowTotal r*K),Nat.zero_le (rowTotal r*W),
        Nat.zero_le (G*K),Nat.zero_le (G*W)]

theorem orderedCatalog_resources (rs : List CountRow) (G K W : ℕ)
    (hi : 2*rs.length+2*G≤K)
    (h : ∀r∈rs,CountsBound W r ∧ r.rankLeft.length+r.rankRight.length≤G) :
    (∀k∈(orderedCatalog rs).result,k.width≤K) ∧
    (orderedCatalog rs).steps≤5000*(totalRowCopies rs+rs.length*(G+4)+1)*(K+W+1) := by
  have ha := familyCatalog_resources .ordinaryLeft [] rs G K W (by simpa using hi) h
  have hb := familyCatalog_resources .ordinaryRight [] rs G K W (by simpa using hi) h
  have hc := familyCatalog_resources .rankLeft [] rs G K W (by simpa using hi) h
  have hd := familyCatalog_resources .rankRight [] rs G K W (by simpa using hi) h
  have scd := appendKeys_steps (familyCatalog .rankLeft [] rs).result (familyCatalog .rankRight [] rs).result K hc.1
  have sbcd := appendKeys_steps (familyCatalog .ordinaryRight [] rs).result
    (appendKeys (familyCatalog .rankLeft [] rs).result (familyCatalog .rankRight [] rs).result).result K hb.1
  have sall := appendKeys_steps (familyCatalog .ordinaryLeft [] rs).result
    (appendKeys (familyCatalog .ordinaryRight [] rs).result
      (appendKeys (familyCatalog .rankLeft [] rs).result (familyCatalog .rankRight [] rs).result).result).result K ha.1
  have s1 := scd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc.2.1) _)
  have s2 := sbcd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb.2.1) _)
  have s3 := sall.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha.2.1) _)
  constructor
  · intro k hk
    simp only [orderedCatalog,appendKeys_result,List.mem_append] at hk
    rcases hk with hk|hk|hk|hk
    · exact ha.1 k hk
    · exact hb.1 k hk
    · exact hc.1 k hk
    · exact hd.1 k hk
  · simp only [orderedCatalog]
    nlinarith [ha.2.2,hb.2.2,hc.2.2,hd.2.2,
      Nat.zero_le (totalRowCopies rs*K),Nat.zero_le (totalRowCopies rs*W),
      Nat.zero_le (rs.length*G*K),Nat.zero_le (rs.length*G*W),
      Nat.zero_le (rs.length*K),Nat.zero_le (rs.length*W)]

theorem orderedRecipeCatalog_resources (A T : SignedWord) (gaps N L D P : ℕ) (fields : List FieldRow)
    (hn : gaps≤N) (hL : 1≤L) (hA : A.width≤L) (hT : T.width≤L) (hi : 2*fields.length≤L)
    (hf : ∀f∈fields,FieldsBound L f ∧ f.weightsLeft.length≤D ∧ f.weightsRight.length≤D)
    (hP : Fintype.card (Label (fieldRecipe A T fields.get gaps) gaps)≤P) :
    (orderedRecipeCatalog A T gaps fields).result.length≤P ∧
    (∀k∈(orderedRecipeCatalog A T gaps fields).result,k.width≤2*fields.length+4*gaps+2) ∧
    (orderedRecipeCatalog A T gaps fields).steps≤
      fields.length*(rowStepBound N L D+10*L+16)+
      5000*(P+fields.length*(2*gaps+4)+1)*
        ((2*fields.length+4*gaps+2)+(6*((N+1)*(L+5))+5)+1)+3 := by
  have hr := rowsRun_resources A T gaps N L D [] fields hn hL hA hT (by simpa using hi) hf
  have hlen := rowsRun_length A T gaps [] fields
  have hg := computedRows_gap_lengths A T gaps [] fields
  have hc := orderedCatalog_resources (rowsRun A T gaps [] fields).result (2*gaps)
    (2*fields.length+4*gaps+2) (6*((N+1)*(L+5))+5) (by rw [hlen]; omega)
    (fun r h => ⟨hr.1 r h,by rw [(hg r h).1,(hg r h).2]; omega⟩)
  rw [hlen,computedRows_total] at hc
  refine ⟨(orderedRecipeCatalog_card A T gaps fields).trans_le hP,hc.1,?_⟩
  have hcs := hc.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hP _) _)))
  change (rowsRun A T gaps [] fields).steps+(orderedCatalog (rowsRun A T gaps [] fields).result).steps+1≤_
  omega

#print axioms familyRowCatalog_decoded
#print axioms familyCatalog_decoded
#print axioms computedRows_data
#print axioms labels_decoded
#print axioms orderedRecipeCatalog_decoded
#print axioms orderedRecipeCatalog_card
#print axioms familyRowCatalog_resources
#print axioms familyCatalog_resources
#print axioms orderedCatalog_resources
#print axioms orderedRecipeCatalog_resources
end Q4.Candidate.ConstructionBitRecipe
