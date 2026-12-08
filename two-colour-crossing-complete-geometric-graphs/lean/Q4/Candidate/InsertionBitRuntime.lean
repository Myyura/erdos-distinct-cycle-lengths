import Q4.Candidate.InsertionBitCandidates

/-! Deterministic insertion implemented over lists of Boolean-word rational
points. The program executes the real candidate generation and real geometric
predicate. Its decoded output is exactly the existing finite-grid batch,
and its recursive execution count has a polynomial upper bound. -/
namespace Q4.Candidate.InsertionBit
open Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.ConvexSeparation Q4.Candidate.UniformInsertion
open Q4.Candidate.OrientationPreservation

def scan (old : List RawPoint) : List RawPoint → Run (Option RawPoint)
  | [] => ⟨none,1⟩
  | p::ps => let t := admissible old p
      if t.result then ⟨some p,t.steps+2⟩
      else let r := scan old ps; ⟨r.result,t.steps+r.steps+2⟩

theorem scan_decode (old xs : List RawPoint)
    (ho : ∀a∈old,a.Valid) (hx : ∀p∈xs,p.Valid) :
    (scan old xs).result.map RawPoint.decode=
      (EffectiveInsertion.scan (EffectiveInsertion.admissible (old.map RawPoint.decode).toFinset)
        (xs.map RawPoint.decode)).1 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have ht := admissible_correct old p ho (hx p (by simp))
    have hi := ih (fun x h => hx x (by simp [h]))
    cases he : (admissible old p).result <;>
      simp [scan,EffectiveInsertion.scan,←ht,he,hi]

theorem scan_mem (old xs : List RawPoint) (p : RawPoint)
    (h : (scan old xs).result=some p) : p∈xs := by
  induction xs with
  | nil => simp [scan] at h
  | cons x xs ih =>
    cases he : (admissible old x).result
    · exact List.mem_cons_of_mem x (ih (by simpa [scan,he] using h))
    · have hp : x=p := by simpa [scan,he] using h
      simp [hp]

theorem scan_steps (old xs : List RawPoint) (L : ℕ) (hL : 1≤L)
    (ho : ∀a∈old,a.Valid) (hx : ∀p∈xs,p.Valid)
    (hwo : ∀a∈old,a.width≤L) (hwx : ∀p∈xs,p.width≤L) :
    (scan old xs).steps≤xs.length*(admissibleBudget old.length L+2)+1 := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih =>
    have ht := admissible_steps old p L hL ho (hx p (by simp)) hwo (hwx p (by simp))
    have hi := ih (fun x h => hx x (by simp [h])) (fun x h => hwx x (by simp [h]))
    cases he : (admissible old p).result <;> simp only [scan,he,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> nlinarith

def choosePoint (M : ℕ) (old : List RawPoint) (r : RawPoint) (delta : RawRat) : Run (Option RawPoint) :=
  let side := gridSideRun M
  let cs := candidates side.result r delta
  let p := scan old cs.result
  ⟨p.result,side.steps+cs.steps+p.steps+2⟩

theorem choosePoint_decode (M : ℕ) (old : List RawPoint) (r : RawPoint) (delta : RawRat)
    (ho : ∀a∈old,a.Valid) (hr : r.Valid) (hd : delta.Valid) :
    (choosePoint M old r delta).result.map RawPoint.decode=
      (EffectiveInsertion.choosePoint M (old.map RawPoint.decode).toFinset r.decode delta.decode).1 := by
  have h := scan_decode old (candidates (gridSide M) r delta).result ho
    (candidates_valid _ r delta hr hd)
  simpa only [choosePoint,gridSideRun_result,EffectiveInsertion.choosePoint,candidates_decode M r delta hr hd] using h

theorem choosePoint_mem (M : ℕ) (old : List RawPoint) (r p : RawPoint) (delta : RawRat)
    (h : (choosePoint M old r delta).result=some p) :
    p∈(candidates (gridSide M) r delta).result := by
  apply scan_mem old _ p
  simpa only [choosePoint,gridSideRun_result] using h

def chooseBudget (N L m : ℕ) : ℕ :=
  candidatesBudget L m+100*(m+1)^2+m^2*(admissibleBudget N (coordinateWidth L m)+2)+5

theorem chooseBudget_mono (N K L m : ℕ) (h : N≤K) : chooseBudget N L m≤chooseBudget K L m := by
  unfold chooseBudget admissibleBudget
  gcongr

theorem choosePoint_steps (M : ℕ) (old : List RawPoint) (r : RawPoint) (delta : RawRat) (L : ℕ)
    (ho : ∀a∈old,a.Valid) (hr : r.Valid) (hd : delta.Valid)
    (hwo : ∀a∈old,a.width≤coordinateWidth L (gridSide M)) (hwr : r.width≤L) (hwd : delta.width≤L) :
    (choosePoint M old r delta).steps≤chooseBudget old.length L (gridSide M) := by
  have hc := candidates_steps (gridSide M) r delta L hr hd hwr hwd
  have hside := gridSideRun_steps_grid M
  have hs := scan_steps old (candidates (gridSide M) r delta).result (coordinateWidth L (gridSide M))
    (by dsimp [coordinateWidth]; omega) ho (candidates_valid _ r delta hr hd) hwo
    (candidates_width _ r delta L hr hd hwr hwd)
  rw [candidates_length] at hs
  simp only [choosePoint,gridSideRun_result,chooseBudget]
  omega

def batch (M : ℕ) (delta : RawRat) (old : List RawPoint) : List RawPoint → Run (Option (List RawPoint))
  | [] => ⟨some [],1⟩
  | r::rs =>
    let p := choosePoint M old r delta
    match p.result with
    | none => ⟨none,p.steps+1⟩
    | some x => let rest := batch M delta (x::old) rs
        ⟨rest.result.map (x::·),p.steps+rest.steps+2⟩

theorem batch_decode (M : ℕ) (delta : RawRat) (old rs : List RawPoint)
    (hd : delta.Valid) (ho : ∀a∈old,a.Valid) (hr : ∀r∈rs,r.Valid) :
    (batch M delta old rs).result.map (List.map RawPoint.decode)=
      (EffectiveInsertion.batch M delta.decode (old.map RawPoint.decode).toFinset
        (rs.map RawPoint.decode)).1 := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih =>
    have hrv := hr r (by simp)
    have hc := choosePoint_decode M old r delta ho hrv hd
    cases he : (choosePoint M old r delta).result with
    | none =>
      have he' : (EffectiveInsertion.choosePoint M (old.map RawPoint.decode).toFinset r.decode delta.decode).1=none := by
        simpa [he] using hc.symm
      simp [batch,he,EffectiveInsertion.batch,he']
    | some p =>
      have hp := candidates_valid (gridSide M) r delta hrv hd p (choosePoint_mem M old r p delta he)
      have he' : (EffectiveInsertion.choosePoint M (old.map RawPoint.decode).toFinset r.decode delta.decode).1=some p.decode := by
        simpa [he] using hc.symm
      have hi := ih (p::old) (by simpa only [List.forall_mem_cons] using ⟨hp,ho⟩)
        (fun x hx => hr x (by simp [hx]))
      simp only [List.map_cons,List.toFinset_cons] at hi
      simp only [batch,he,EffectiveInsertion.batch,List.map_cons,he',Option.map_map]
      rw [←hi]
      cases (batch M delta (p::old) rs).result <;> rfl

theorem batch_output_valid (M : ℕ) (delta : RawRat) (old rs ps : List RawPoint)
    (hd : delta.Valid) (hr : ∀r∈rs,r.Valid) (h : (batch M delta old rs).result=some ps) :
    ∀p∈ps,p.Valid := by
  induction rs generalizing old ps with
  | nil => simp [batch] at h; subst ps; simp
  | cons r rs ih =>
    have hrv := hr r (by simp)
    cases he : (choosePoint M old r delta).result with
    | none => simp [batch,he] at h
    | some p =>
      have hp := candidates_valid (gridSide M) r delta hrv hd p (choosePoint_mem M old r p delta he)
      cases ht : (batch M delta (p::old) rs).result with
      | none => simp [batch,he,ht] at h
      | some tail =>
        have htvalid := ih (p::old) tail (fun x hx => hr x (by simp [hx])) ht
        have heq : p::tail=ps := by simpa [batch,he,ht] using h
        subst ps
        simpa only [List.forall_mem_cons] using ⟨hp,htvalid⟩

theorem batch_output_width (M : ℕ) (delta : RawRat) (old rs ps : List RawPoint) (L : ℕ)
    (hd : delta.Valid) (hr : ∀r∈rs,r.Valid) (hwd : delta.width≤L) (hwr : ∀r∈rs,r.width≤L)
    (h : (batch M delta old rs).result=some ps) :
    ∀p∈ps,p.width≤coordinateWidth L (gridSide M) := by
  induction rs generalizing old ps with
  | nil => simp [batch] at h; subst ps; simp
  | cons r rs ih =>
    cases he : (choosePoint M old r delta).result with
    | none => simp [batch,he] at h
    | some p =>
      have hp := candidates_width (gridSide M) r delta L (hr r (by simp)) hd
        (hwr r (by simp)) hwd p (choosePoint_mem M old r p delta he)
      cases ht : (batch M delta (p::old) rs).result with
      | none => simp [batch,he,ht] at h
      | some tail =>
        have hw := ih (p::old) tail (fun x hx => hr x (by simp [hx]))
          (fun x hx => hwr x (by simp [hx])) ht
        have heq : p::tail=ps := by simpa [batch,he,ht] using h
        subst ps
        simpa only [List.forall_mem_cons] using ⟨hp,hw⟩

def batchBudget (M N R L : ℕ) : ℕ := R*(chooseBudget (N+R) L (gridSide M)+3)+1

theorem batch_steps (M : ℕ) (delta : RawRat) (old rs : List RawPoint) (L : ℕ)
    (hd : delta.Valid) (ho : ∀a∈old,a.Valid) (hr : ∀r∈rs,r.Valid)
    (hwo : ∀a∈old,a.width≤coordinateWidth L (gridSide M))
    (hwr : ∀r∈rs,r.width≤L) (hwd : delta.width≤L) :
    (batch M delta old rs).steps≤batchBudget M old.length rs.length L := by
  induction rs generalizing old with
  | nil => simp [batch,batchBudget]
  | cons r rs ih =>
    have hc := choosePoint_steps M old r delta L ho (hr r (by simp)) hd hwo (hwr r (by simp)) hwd
    have hcm := chooseBudget_mono old.length (old.length+(r::rs).length) L (gridSide M) (by omega)
    have hc' := hc.trans hcm
    cases he : (choosePoint M old r delta).result with
    | none =>
      simp only [batch,he,batchBudget,List.length_cons]
      simp only [List.length_cons] at hc'
      nlinarith
    | some p =>
      have hm := choosePoint_mem M old r p delta he
      have hp := candidates_valid (gridSide M) r delta (hr r (by simp)) hd p hm
      have hwp := candidates_width (gridSide M) r delta L (hr r (by simp)) hd (hwr r (by simp)) hwd p hm
      have hi := ih (p::old) (by simpa only [List.forall_mem_cons] using ⟨hp,ho⟩)
        (fun x hx => hr x (by simp [hx])) (by simpa only [List.forall_mem_cons] using ⟨hwp,hwo⟩)
        (fun x hx => hwr x (by simp [hx]))
      simp only [batch,he,batchBudget,List.length_cons]
      simp only [batchBudget,List.length_cons] at hi hc'
      have heq : old.length+1+rs.length=old.length+(rs.length+1) := by omega
      rw [heq] at hi
      nlinarith

theorem batch_correct (M : ℕ) (delta : RawRat) (old rs : List RawPoint)
    (hd : delta.Valid) (ho : ∀a∈old,a.Valid) (hr : ∀r∈rs,r.Valid)
    (hsize : (old.map RawPoint.decode).toFinset.card+rs.length≤M)
    (hgp : GeneralPosition (old.map RawPoint.decode).toFinset)
    (eta : ℚ) (heta : 0<eta) (hdp : 0<delta.decode) (hq : delta.decode≤1/4) (hm : delta.decode≤eta/8)
    (hproto : ∀r∈rs,phi r.decode≤-eta ∧ |r.decode.2|+delta.decode/2≤2) :
    ∃ps, (batch M delta old rs).result=some ps ∧
      ps.length=rs.length ∧ (ps.map RawPoint.decode).Nodup ∧
      (∀p∈ps,p.decode∉(old.map RawPoint.decode).toFinset) ∧
      GeneralPosition ((old.map RawPoint.decode).toFinset∪(ps.map RawPoint.decode).toFinset) ∧
      List.Forall₂ (Placed M delta.decode) (rs.map RawPoint.decode) (ps.map RawPoint.decode) := by
  have hrun := batch_decode M delta old rs hd ho hr
  obtain ⟨qs,hqrun,hlen,hnd,hout,hgen,hplaced⟩ := EffectiveInsertion.batch_correct M
    (old.map RawPoint.decode).toFinset (rs.map RawPoint.decode)
    (by simpa using hsize) hgp eta delta.decode heta hdp hq hm (by
      intro r hr'
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr'
      exact hproto x hx)
  rw [hqrun] at hrun
  cases he : (batch M delta old rs).result with
  | none => simp [he] at hrun
  | some ps =>
    have heq : ps.map RawPoint.decode=qs := by simpa [he] using hrun
    refine ⟨ps,rfl,?_,?_,?_,?_,?_⟩
    · simpa [←heq] using hlen
    · simpa [heq] using hnd
    · intro p hp
      exact hout p.decode (heq ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
    · simpa [heq] using hgen
    · simpa [heq] using hplaced

#print axioms scan_decode
#print axioms scan_mem
#print axioms scan_steps
#print axioms choosePoint_decode
#print axioms choosePoint_mem
#print axioms chooseBudget_mono
#print axioms choosePoint_steps
#print axioms batch_decode
#print axioms batch_output_valid
#print axioms batch_output_width
#print axioms batch_steps
#print axioms batch_correct
end Q4.Candidate.InsertionBit
