import Q4.Candidate.ConstructionBitRecipeRows

/-! Explicit copy directories. A key records the prototype family, site and
gap; repeated occurrences are separate copies, distinguished by list position.
Binary counts are expanded by bit recursion, never by a native Nat decoder. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic

inductive Family where | ordinaryLeft | ordinaryRight | rankLeft | rankRight
  deriving Repr,DecidableEq

structure Key where
  family : Family
  site : Word
  gap : Word
  deriving Repr,DecidableEq

def Key.width (k : Key) : ℕ := k.site.length+k.gap.length

def Key.decode (k : Key) : Family×ℕ×ℕ := (k.family,value k.site,value k.gap)

def copyKey (k : Key) : Run Key :=
  let s := copyWord k.site
  let g := copyWord k.gap
  ⟨⟨k.family,s.result,g.result⟩,s.steps+g.steps+3⟩

theorem copyKey_result (k : Key) : (copyKey k).result=k := by
  simp [copyKey,copyWord_result]

theorem copyKey_steps (k : Key) : (copyKey k).steps=k.width+5 := by
  simp [copyKey,copyWord_steps,Key.width]; omega

def appendKeys : List Key → List Key → Run (List Key)
  | [],ys => ⟨ys,1⟩
  | x::xs,ys => let c := copyKey x; let r := appendKeys xs ys
               ⟨c.result::r.result,c.steps+r.steps+1⟩

theorem appendKeys_result (xs ys : List Key) : (appendKeys xs ys).result=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendKeys,copyKey_result,ih]

theorem appendKeys_steps (xs ys : List Key) (K : ℕ) (h : ∀k∈xs,k.width≤K) :
    (appendKeys xs ys).steps≤xs.length*(K+6)+1 := by
  induction xs with
  | nil => simp [appendKeys]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    simp only [appendKeys,copyKey_steps,List.length_cons]
    nlinarith

def appendUnits : List Unit → List Unit → Run (List Unit)
  | [],ys => ⟨ys,1⟩
  | _::xs,ys => let r := appendUnits xs ys; ⟨()::r.result,r.steps+1⟩

theorem appendUnits_length (xs ys : List Unit) : (appendUnits xs ys).result.length=xs.length+ys.length := by
  induction xs with
  | nil => simp [appendUnits]
  | cons x xs ih => simp [appendUnits,ih]; omega

theorem appendUnits_steps (xs ys : List Unit) : (appendUnits xs ys).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendUnits,ih]

def unary : Word → Run (List Unit)
  | [] => ⟨[],1⟩
  | b::bs =>
    let old := unary bs
    let twice := appendUnits old.result old.result
    ⟨if b then ()::twice.result else twice.result,old.steps+twice.steps+2⟩

theorem unary_length (w : Word) : (unary w).result.length=value w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [unary,value,bit,appendUnits_length,ih] <;> omega

theorem unary_steps (w : Word) : (unary w).steps≤4*value w+3*w.length+1 := by
  induction w with
  | nil => simp [unary,value]
  | cons b bs ih => cases b <;> simp only [unary,appendUnits_steps,unary_length,value,bit,
      Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

def emitUnits (k : Key) : List Unit → Run (List Key)
  | [] => ⟨[],1⟩
  | _::us => let c := copyKey k; let r := emitUnits k us
             ⟨c.result::r.result,c.steps+r.steps+1⟩

theorem emitUnits_result (k : Key) (us : List Unit) :
    (emitUnits k us).result=List.replicate us.length k := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [emitUnits,copyKey_result,ih,List.replicate_succ]

theorem emitUnits_steps (k : Key) (us : List Unit) :
    (emitUnits k us).steps=us.length*(k.width+6)+1 := by
  induction us with
  | nil => simp [emitUnits]
  | cons u us ih => simp [emitUnits,copyKey_steps,ih]; ring

def emit (k : Key) (count : Word) : Run (List Key) :=
  let u := unary count
  let e := emitUnits k u.result
  ⟨e.result,u.steps+e.steps+1⟩

theorem emit_result (k : Key) (count : Word) : (emit k count).result=List.replicate (value count) k := by
  simp only [emit,emitUnits_result,unary_length]

theorem emit_steps (k : Key) (count : Word) :
    (emit k count).steps≤value count*(k.width+10)+3*count.length+3 := by
  have h := unary_steps count
  simp only [emit,emitUnits_steps,unary_length]
  nlinarith

structure Group where
  key : Key
  count : Word
  deriving Repr

def Group.decode (g : Group) : (Family×ℕ×ℕ)×ℕ := (g.key.decode,value g.count)

def totalCopies (gs : List Group) : ℕ := (gs.map (fun g => value g.count)).sum

def catalog : List Group → Run (List Key)
  | [] => ⟨[],1⟩
  | g::gs =>
    let row := emit g.key g.count
    let rest := catalog gs
    let joined := appendKeys row.result rest.result
    ⟨joined.result,row.steps+rest.steps+joined.steps+2⟩

theorem catalog_result (gs : List Group) :
    (catalog gs).result=gs.flatMap (fun g => List.replicate (value g.count) g.key) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [catalog,appendKeys_result,emit_result,ih]

theorem catalog_length (gs : List Group) : (catalog gs).result.length=totalCopies gs := by
  rw [catalog_result]
  simp [totalCopies,List.length_flatMap]

theorem catalog_decoded (gs : List Group) :
    (catalog gs).result.map Key.decode=
      (gs.map Group.decode).flatMap (fun g => List.replicate g.2 g.1) := by
  simp [catalog_result,List.map_flatMap,List.flatMap_map,Group.decode]

theorem catalog_resources (gs : List Group) (K W : ℕ)
    (h : ∀g∈gs,g.key.width≤K ∧ g.count.length≤W) :
    (∀k∈(catalog gs).result,k.width≤K) ∧
    (catalog gs).steps≤100*(totalCopies gs+gs.length+1)*(K+W+1) := by
  induction gs with
  | nil => simp [catalog,totalCopies]; omega
  | cons g gs ih =>
    have hg := h g (by simp)
    have ht := ih (fun g hg => h g (by simp [hg]))
    have he := emit_steps g.key g.count
    have hem : ∀k∈(emit g.key g.count).result,k.width≤K := by
      intro k hk
      rw [emit_result] at hk
      exact (List.mem_replicate.mp hk).2 ▸ hg.1
    have ha := appendKeys_steps (emit g.key g.count).result (catalog gs).result K hem
    have hlen : (emit g.key g.count).result.length=value g.count := by rw [emit_result,List.length_replicate]
    rw [hlen] at ha
    constructor
    · intro k hk
      simp only [catalog,appendKeys_result,List.mem_append] at hk
      rcases hk with hk|hk
      · exact hem k hk
      · exact ht.1 k hk
    · simp only [catalog,totalCopies,List.map_cons,List.sum_cons,List.length_cons]
      change _≤100*(value g.count+totalCopies gs+(gs.length+1)+1)*(K+W+1)
      have hek : value g.count*(g.key.width+10)≤value g.count*(K+10) := Nat.mul_le_mul_left _ (by omega)
      nlinarith [ht.2,Nat.zero_le (totalCopies gs*K),Nat.zero_le (totalCopies gs*W),
        Nat.zero_le (value g.count*K),Nat.zero_le (value g.count*W),
        Nat.zero_le (gs.length*K),Nat.zero_le (gs.length*W)]

/-- One group for each rank gap. Binary indices advance via the proved adder. -/
def rankGroups (family : Family) (site gap : Word) : List Word → Run (List Group)
  | [] => ⟨[],1⟩
  | w::ws =>
    let s := copyWord site
    let g := copyWord gap
    let c := copyWord w
    let next := add gap [true]
    let rest := rankGroups family site next.result ws
    ⟨⟨⟨family,s.result,g.result⟩,c.result⟩::rest.result,s.steps+g.steps+c.steps+next.steps+rest.steps+4⟩

theorem rankGroups_length (family : Family) (site gap : Word) (ws : List Word) :
    (rankGroups family site gap ws).result.length=ws.length := by
  induction ws generalizing gap with
  | nil => rfl
  | cons w ws ih => simp [rankGroups,ih]

theorem rankGroups_counts (family : Family) (site gap : Word) (ws : List Word) :
    (rankGroups family site gap ws).result.map (fun g => value g.count)=ws.map value := by
  induction ws generalizing gap with
  | nil => rfl
  | cons w ws ih => simp [rankGroups,copyWord_result,ih]

theorem rankGroups_decode (family : Family) (site gap : Word) (ws : List Word) :
    (rankGroups family site gap ws).result.map Group.decode=
      ws.mapIdx (fun i w => ((family,value site,value gap+i),value w)) := by
  induction ws generalizing gap with
  | nil => rfl
  | cons w ws ih =>
    simp only [rankGroups,List.map_cons,copyWord_result,Group.decode,Key.decode,ih,List.mapIdx_cons,Nat.add_zero]
    congr 1
    congr 1
    funext i w
    simp [add_value,value,bit]
    omega

theorem rankGroups_resources (family : Family) (site gap : Word) (ws : List Word) (K W : ℕ)
    (hi : site.length+gap.length+2*ws.length≤K) (hw : ∀w∈ws,w.length≤W) :
    (∀g∈(rankGroups family site gap ws).result,g.key.width≤K ∧ g.count.length≤W) ∧
    (rankGroups family site gap ws).steps≤ws.length*(12*K+W+20)+1 := by
  induction ws generalizing gap with
  | nil => simp [rankGroups]
  | cons w ws ih =>
    have hn := add_length gap [true]
    have sn := add_steps gap [true]
    simp only [List.length_cons,List.length_nil] at hn sn
    have hn' : site.length+(add gap [true]).result.length+2*ws.length≤K := by
      simp only [List.length_cons] at hi
      omega
    have ht := ih (add gap [true]).result hn' (fun v hv => hw v (by simp [hv]))
    have hww := hw w (by simp)
    constructor
    · intro g hg
      simp only [rankGroups,copyWord_result,List.mem_cons] at hg
      rcases hg with rfl|hg
      · exact ⟨by simp only [Key.width]; simp only [List.length_cons] at hi; omega,hww⟩
      · exact ht.1 g hg
    · simp only [rankGroups,copyWord_steps,List.length_cons]
      simp only [List.length_cons] at hi
      nlinarith [ht.2]

def appendGroups : List Group → List Group → Run (List Group)
  | [],ys => ⟨ys,1⟩
  | g::gs,ys => let r := appendGroups gs ys; ⟨g::r.result,r.steps+1⟩

theorem appendGroups_result (xs ys : List Group) : (appendGroups xs ys).result=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendGroups,ih]

theorem appendGroups_steps (xs ys : List Group) : (appendGroups xs ys).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendGroups,ih]

/-- Assemble the four prototype families; ordinary groups use gap zero. -/
def rowGroups (site : Word) (r : CountRow) : Run (List Group) :=
  let l := rankGroups .rankLeft site [] r.rankLeft
  let rr := rankGroups .rankRight site [] r.rankRight
  let joined := appendGroups l.result rr.result
  ⟨⟨⟨.ordinaryLeft,site,[]⟩,r.ordinaryLeft⟩::⟨⟨.ordinaryRight,site,[]⟩,r.ordinaryRight⟩::joined.result,
    l.steps+rr.steps+joined.steps+5⟩

theorem rowGroups_counts (site : Word) (r : CountRow) :
    (rowGroups site r).result.map (fun g => value g.count)=
      [value r.ordinaryLeft,value r.ordinaryRight]++r.rankLeft.map value++r.rankRight.map value := by
  simp [rowGroups,appendGroups_result,List.map_append,rankGroups_counts]

theorem rowGroups_decode (site : Word) (r : CountRow) :
    (rowGroups site r).result.map Group.decode=
      [((.ordinaryLeft,value site,0),value r.ordinaryLeft),((.ordinaryRight,value site,0),value r.ordinaryRight)]++
      r.rankLeft.mapIdx (fun i w => ((.rankLeft,value site,i),value w))++
      r.rankRight.mapIdx (fun i w => ((.rankRight,value site,i),value w)) := by
  simp [rowGroups,appendGroups_result,List.map_append,rankGroups_decode,Group.decode,Key.decode,value]

def rowCatalog (site : Word) (r : CountRow) : Run (List Key) :=
  let gs := rowGroups site r
  let out := catalog gs.result
  ⟨out.result,gs.steps+out.steps+1⟩

theorem rowCatalog_length (site : Word) (r : CountRow) :
    (rowCatalog site r).result.length=value r.ordinaryLeft+value r.ordinaryRight+
      (r.rankLeft.map value).sum+(r.rankRight.map value).sum := by
  simp [rowCatalog,catalog_length,totalCopies,rowGroups_counts]
  omega

/-- The output directory has exactly the two ordinary multiplicities and
all gap multiplicities of the actual decoded recipe, without a count oracle. -/
theorem rowCatalog_recipe {S : ℕ} (A T : SignedWord) (rows : Fin S→FieldRow) (gaps : ℕ)
    (j : Fin S) (jw : Word) (hj : value jw=j.val) :
    (rowCatalog jw (rowRun A T jw (rows j) gaps).result).result.length=
      ProgramCount.ordinaryLeft (fieldRecipe A T rows gaps) j+
      ProgramCount.ordinaryRight (fieldRecipe A T rows gaps) j+
      ((List.range gaps).map (ProgramCount.rankLeft (fieldRecipe A T rows gaps) j)).sum+
      ((List.range gaps).map (ProgramCount.rankRight (fieldRecipe A T rows gaps) j)).sum := by
  have h := rowRun_recipe A T rows gaps j jw hj
  have hh := congrArg (fun p : ℕ×ℕ×List ℕ×List ℕ => p.1+p.2.1+p.2.2.1.sum+p.2.2.2.sum) h
  simpa only [CountRow.decode,rowCatalog_length] using hh

def rowTotal (r : CountRow) : ℕ := value r.ordinaryLeft+value r.ordinaryRight+
  (r.rankLeft.map value).sum+(r.rankRight.map value).sum

theorem rowGroups_length (site : Word) (r : CountRow) :
    (rowGroups site r).result.length=r.rankLeft.length+r.rankRight.length+2 := by
  simp [rowGroups,appendGroups_result,rankGroups_length]

theorem rowGroups_total (site : Word) (r : CountRow) : totalCopies (rowGroups site r).result=rowTotal r := by
  simp [totalCopies,rowGroups_counts,rowTotal]; omega

theorem rowGroups_resources (site : Word) (r : CountRow) (K W : ℕ)
    (hi : site.length+2*(r.rankLeft.length+r.rankRight.length)≤K) (h : CountsBound W r) :
    (∀g∈(rowGroups site r).result,g.key.width≤K ∧ g.count.length≤W) ∧
    (rowGroups site r).steps≤(r.rankLeft.length+r.rankRight.length)*(12*K+W+21)+8 := by
  have hl := rankGroups_resources .rankLeft site [] r.rankLeft K W (by simp; omega) h.2.2.1
  have hr := rankGroups_resources .rankRight site [] r.rankRight K W (by simp; omega) h.2.2.2
  constructor
  · intro g hg
    simp only [rowGroups,appendGroups_result,List.mem_cons,List.mem_append] at hg
    rcases hg with rfl|rfl|hg|hg
    · exact ⟨by simp [Key.width]; omega,h.1⟩
    · exact ⟨by simp [Key.width]; omega,h.2.1⟩
    · exact hl.1 g hg
    · exact hr.1 g hg
  · simp only [rowGroups,appendGroups_steps,rankGroups_length]
    nlinarith [hl.2,hr.2]

theorem rowCatalog_resources (site : Word) (r : CountRow) (K W : ℕ)
    (hi : site.length+2*(r.rankLeft.length+r.rankRight.length)≤K) (h : CountsBound W r) :
    (∀k∈(rowCatalog site r).result,k.width≤K) ∧
    (rowCatalog site r).steps≤200*(rowTotal r+r.rankLeft.length+r.rankRight.length+3)*(K+W+1) := by
  have hg := rowGroups_resources site r K W hi h
  have hc := catalog_resources (rowGroups site r).result K W hg.1
  rw [rowGroups_length,rowGroups_total] at hc
  refine ⟨hc.1,?_⟩
  simp only [rowCatalog]
  nlinarith [hg.2,hc.2,Nat.zero_le (rowTotal r*K),Nat.zero_le (rowTotal r*W),
    Nat.zero_le (r.rankLeft.length*K),Nat.zero_le (r.rankLeft.length*W),
    Nat.zero_le (r.rankRight.length*K),Nat.zero_le (r.rankRight.length*W)]

def totalRowCopies (rs : List CountRow) : ℕ := (rs.map rowTotal).sum

/-- Expand all sites, with binary site increments and explicit key copying. -/
def allCatalog (site : Word) : List CountRow → Run (List Key)
  | [] => ⟨[],1⟩
  | r::rs =>
    let here := rowCatalog site r
    let next := add site [true]
    let rest := allCatalog next.result rs
    let joined := appendKeys here.result rest.result
    ⟨joined.result,here.steps+next.steps+rest.steps+joined.steps+3⟩

theorem allCatalog_length (site : Word) (rs : List CountRow) :
    (allCatalog site rs).result.length=totalRowCopies rs := by
  induction rs generalizing site with
  | nil => rfl
  | cons r rs ih => simp [allCatalog,appendKeys_result,rowCatalog_length,ih,totalRowCopies,rowTotal]

theorem allCatalog_resources (site : Word) (rs : List CountRow) (G K W : ℕ)
    (hi : site.length+2*rs.length+2*G≤K)
    (h : ∀r∈rs,CountsBound W r ∧ r.rankLeft.length+r.rankRight.length≤G) :
    (∀k∈(allCatalog site rs).result,k.width≤K) ∧
    (allCatalog site rs).steps≤1000*(totalRowCopies rs+rs.length*(G+4)+1)*(K+W+1) := by
  induction rs generalizing site with
  | nil => simp [allCatalog,totalRowCopies]; omega
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrc := rowCatalog_resources site r K W (by simp only [List.length_cons] at hi; omega) hr.1
    have hn := add_length site [true]
    have sn := add_steps site [true]
    simp only [List.length_cons,List.length_nil] at hn sn
    have hidx : (add site [true]).result.length+2*rs.length+2*G≤K := by
      simp only [List.length_cons] at hi; omega
    have ht := ih (add site [true]).result hidx (fun r hr => h r (by simp [hr]))
    have ha := appendKeys_steps (rowCatalog site r).result (allCatalog (add site [true]).result rs).result K hrc.1
    have hlen : (rowCatalog site r).result.length=rowTotal r := rowCatalog_length site r
    rw [hlen] at ha
    constructor
    · intro k hk
      simp only [allCatalog,appendKeys_result,List.mem_append] at hk
      rcases hk with hk|hk
      · exact hrc.1 k hk
      · exact ht.1 k hk
    · have hhead : (rowCatalog site r).steps≤200*(rowTotal r+G+3)*(K+W+1) :=
        hrc.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      simp only [allCatalog,totalRowCopies,List.map_cons,List.sum_cons,List.length_cons]
      change _≤1000*(rowTotal r+totalRowCopies rs+(rs.length+1)*(G+4)+1)*(K+W+1)
      have hsite : site.length≤K := by simp only [List.length_cons] at hi; omega
      nlinarith [ht.2,Nat.zero_le (rowTotal r*K),Nat.zero_le (rowTotal r*W),
        Nat.zero_le (G*K),Nat.zero_le (G*W)]

/-- Complete finite field-table to copy-directory algorithm. -/
def recipeCatalog (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) : Run (List Key) :=
  let rows := rowsRun A T gaps [] fields
  let out := allCatalog [] rows.result
  ⟨out.result,rows.steps+out.steps+1⟩

theorem multiplicity_list_sum (slope : ℕ) (weight : ℕ→ℕ) (n : ℕ) :
    ((List.range n).map (RankCorrection.multiplicity slope weight)).sum=
      RankCorrection.copyCount slope weight n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,RankCorrection.copyCount,ih]

theorem rowRun_total {S : ℕ} (A T : SignedWord) (rows : Fin S→FieldRow) (gaps : ℕ)
    (j : Fin S) (jw : Word) (hj : value jw=j.val) :
    rowTotal (rowRun A T jw (rows j) gaps).result=
      ProgramCount.ordinaryLeft (fieldRecipe A T rows gaps) j+
      ProgramCount.ordinaryRight (fieldRecipe A T rows gaps) j+
      RankCorrection.copyCount (value (rows j).slopeLeft) (weightValue (rows j).weightsLeft) gaps+
      RankCorrection.copyCount (value (rows j).slopeRight) (weightValue (rows j).weightsRight) gaps := by
  have hh := rowCatalog_recipe A T rows gaps j jw hj
  rw [rowCatalog_length] at hh
  have hleft : ProgramCount.rankLeft (fieldRecipe A T rows gaps) j=
      RankCorrection.multiplicity (value (rows j).slopeLeft) (weightValue (rows j).weightsLeft) := rfl
  have hright : ProgramCount.rankRight (fieldRecipe A T rows gaps) j=
      RankCorrection.multiplicity (value (rows j).slopeRight) (weightValue (rows j).weightsRight) := rfl
  rw [hleft,hright,multiplicity_list_sum,multiplicity_list_sum] at hh
  exact hh

theorem mapIdx_ofFn {α β : Type*} (xs : List α) (f : ℕ→α→β) :
    xs.mapIdx f=List.ofFn (fun i : Fin xs.length => f i.val (xs.get i)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem computedRows_total (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) :
    totalRowCopies (rowsRun A T gaps [] fields).result=
      Fintype.card (ProgramCount.Label (fieldRecipe A T fields.get gaps) gaps) := by
  let size : ℕ×ℕ×List ℕ×List ℕ → ℕ := fun p => p.1+p.2.1+p.2.2.1.sum+p.2.2.2.sum
  have hh := congrArg (fun xs => (xs.map size).sum) (rowsRun_values A T gaps [] fields)
  have he : totalRowCopies (rowsRun A T gaps [] fields).result=
      ((fields.mapIdx (fun i f => (rowRun A T i.bits f gaps).result.decode)).map size).sum := by
    calc
      _ = (((rowsRun A T gaps [] fields).result.map CountRow.decode).map size).sum := by
        rw [List.map_map]
        rfl
      _ = _ := by simpa only [value,Nat.zero_add] using hh
  rw [he,mapIdx_ofFn,List.map_ofFn,List.sum_ofFn,ProgramCount.label_card]
  apply Finset.sum_congr rfl
  intro j _
  exact rowRun_total A T fields.get gaps j j.val.bits (value_bits j.val)

theorem recipeCatalog_card (A T : SignedWord) (gaps : ℕ) (fields : List FieldRow) :
    (recipeCatalog A T gaps fields).result.length=
      Fintype.card (ProgramCount.Label (fieldRecipe A T fields.get gaps) gaps) := by
  exact (allCatalog_length [] _).trans (computedRows_total A T gaps fields)

theorem computedRows_gap_lengths (A T : SignedWord) (gaps : ℕ) (j : Word) (fields : List FieldRow) :
    ∀r∈(rowsRun A T gaps j fields).result,r.rankLeft.length=gaps ∧ r.rankRight.length=gaps := by
  induction fields generalizing j with
  | nil => simp [rowsRun]
  | cons f fs ih =>
    intro r hr
    simp only [rowsRun,List.mem_cons] at hr
    rcases hr with rfl|hr
    · exact ⟨scan_count_length _ _ _,scan_count_length _ _ _⟩
    · exact ih _ r hr

/-- End-to-end directory cost. The size premise concerns the existing label
cardinality, whose equality with the computed directory is proved above. -/
theorem recipeCatalog_resources (A T : SignedWord) (gaps N L D P : ℕ) (fields : List FieldRow)
    (hn : gaps≤N) (hL : 1≤L) (hA : A.width≤L) (hT : T.width≤L) (hi : 2*fields.length≤L)
    (hf : ∀f∈fields,FieldsBound L f ∧ f.weightsLeft.length≤D ∧ f.weightsRight.length≤D)
    (hP : Fintype.card (ProgramCount.Label (fieldRecipe A T fields.get gaps) gaps)≤P) :
    (recipeCatalog A T gaps fields).result.length≤P ∧
    (∀k∈(recipeCatalog A T gaps fields).result,k.width≤2*fields.length+4*gaps+2) ∧
    (recipeCatalog A T gaps fields).steps≤
      fields.length*(rowStepBound N L D+10*L+16)+
      1000*(P+fields.length*(2*gaps+4)+1)*
        ((2*fields.length+4*gaps+2)+(6*((N+1)*(L+5))+5)+1)+3 := by
  have hr := rowsRun_resources A T gaps N L D [] fields hn hL hA hT (by simpa using hi) hf
  have hlen := rowsRun_length A T gaps [] fields
  have hg := computedRows_gap_lengths A T gaps [] fields
  have hc := allCatalog_resources [] (rowsRun A T gaps [] fields).result (2*gaps)
    (2*fields.length+4*gaps+2) (6*((N+1)*(L+5))+5) (by simp only [List.length_nil,hlen]; omega)
    (fun r h => ⟨hr.1 r h,by rw [(hg r h).1,(hg r h).2]; omega⟩)
  rw [hlen,computedRows_total] at hc
  refine ⟨(recipeCatalog_card A T gaps fields).trans_le hP,hc.1,?_⟩
  have hcs := hc.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hP _) _)))
  change (rowsRun A T gaps [] fields).steps+(allCatalog [] (rowsRun A T gaps [] fields).result).steps+1≤_
  omega

#print axioms unary_length
#print axioms unary_steps
#print axioms emit_result
#print axioms emit_steps
#print axioms catalog_decoded
#print axioms catalog_resources
#print axioms rankGroups_decode
#print axioms rankGroups_resources
#print axioms rowGroups_decode
#print axioms rowCatalog_recipe
#print axioms rowCatalog_resources
#print axioms allCatalog_length
#print axioms allCatalog_resources
#print axioms rowRun_total
#print axioms computedRows_total
#print axioms recipeCatalog_card
#print axioms recipeCatalog_resources
end Q4.Candidate.ConstructionBitRecipe
