import Q4.Candidate.ConstructionBitGeometryPrototypeResources
import Q4.Candidate.ConstructionBitRecipeCatalog

/-! Binary-key lookup into the four concrete prototype tables. Both site and
gap indices are consumed by repeated word zero tests and decrements. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitRecipe Q4.Candidate.EncodedReduction
open Q4.Candidate.ConvexSeparation Q4.Candidate.OriginalVertexLayout

def readAt {α : Type*} (default : α) : List α → Word → Run α
  | [],_ => ⟨default,1⟩
  | x::xs,ix =>
    let z := BinaryWordArithmetic.compare ix []
    if z.result.2 then ⟨x,z.steps+3⟩
    else let d := subtract ix [true]; let r := readAt default xs d.result
      ⟨r.result,z.steps+d.steps+r.steps+4⟩

theorem readAt_result {α : Type*} (default : α) (xs : List α) (ix : Word) :
    (readAt default xs ix).result=(xs[value ix]?).getD default := by
  induction xs generalizing ix with
  | nil => simp [readAt]
  | cons x xs ih =>
    have hz := (compare_correct ix []).2
    simp only [value] at hz
    simp only [readAt]
    split_ifs with h
    · simp [hz.mp h]
    · have hp : 0<value ix := by
        have hn : value ix≠0 := fun e => h (hz.mpr e)
        omega
      have hs := subtract_value ix [true] (by simp only [value,bit,ite_true]; omega)
      have hv : value (subtract ix [true]).result+1=value ix := by simpa [value,bit] using hs
      rw [ih,←hv]
      rfl

theorem readAt_preserves {α : Type*} (P : α→Prop) (default : α) (xs : List α) (ix : Word)
    (hd : P default) (hx : ∀x∈xs,P x) : P (readAt default xs ix).result := by
  induction xs generalizing ix with
  | nil => exact hd
  | cons x xs ih =>
    simp only [readAt]
    split_ifs
    · exact hx x (by simp)
    · exact ih _ (fun y hy => hx y (by simp [hy]))

theorem readAt_steps {α : Type*} (default : α) (xs : List α) (ix : Word) (L : ℕ) (hL : 1≤L) (hi : ix.length≤L) :
    (readAt default xs ix).steps≤xs.length*(30*L+30)+1 := by
  induction xs generalizing ix with
  | nil => simp [readAt]
  | cons x xs ih =>
    have hz := compare_steps ix []
    have hd := subtract_steps ix [true]
    have hl : (subtract ix [true]).result.length≤L := by simp only [subtract_length,List.length_cons,List.length_nil]; omega
    have hr := ih (subtract ix [true]).result hl
    simp only [List.length_nil,List.length_cons] at hz hd
    simp only [readAt,List.length_cons]
    split_ifs <;> simp only <;> nlinarith

def defaultPoint : RawPoint := (rawZero,rawZero)

def readKey (t : PrototypeTables) (k : Key) : Run RawPoint :=
  match k.family with
  | .ordinaryLeft => readAt defaultPoint t.ordinaryLeft k.site
  | .ordinaryRight => readAt defaultPoint t.ordinaryRight k.site
  | .rankLeft =>
      let row := readAt [] t.rankLeft k.site
      let p := readAt defaultPoint row.result k.gap
      ⟨p.result,row.steps+p.steps+2⟩
  | .rankRight =>
      let row := readAt [] t.rankRight k.site
      let p := readAt defaultPoint row.result k.gap
      ⟨p.result,row.steps+p.steps+2⟩

def PrototypeTables.Valid (t : PrototypeTables) : Prop :=
  (∀p∈t.ordinaryLeft,p.Valid) ∧ (∀p∈t.ordinaryRight,p.Valid) ∧
  (∀row∈t.rankLeft,∀p∈row,p.Valid) ∧ (∀row∈t.rankRight,∀p∈row,p.Valid)

def PrototypeTables.Width (t : PrototypeTables) (L : ℕ) : Prop :=
  (∀p∈t.ordinaryLeft,p.width≤L) ∧ (∀p∈t.ordinaryRight,p.width≤L) ∧
  (∀row∈t.rankLeft,∀p∈row,p.width≤L) ∧ (∀row∈t.rankRight,∀p∈row,p.width≤L)

def PrototypeTables.Dimensions (t : PrototypeTables) (S G : ℕ) : Prop :=
  t.ordinaryLeft.length≤S ∧ t.ordinaryRight.length≤S ∧ t.rankLeft.length≤S ∧ t.rankRight.length≤S ∧
  (∀row∈t.rankLeft,row.length≤G) ∧ (∀row∈t.rankRight,row.length≤G)

theorem readKey_valid (t : PrototypeTables) (k : Key) (ht : t.Valid) : (readKey t k).result.Valid := by
  have hz : defaultPoint.Valid := ⟨rawZero_valid,rawZero_valid⟩
  cases k with
  | mk family site gap =>
    cases family
    · exact readAt_preserves _ _ _ _ hz ht.1
    · exact readAt_preserves _ _ _ _ hz ht.2.1
    · exact readAt_preserves _ _ _ _ hz (readAt_preserves _ _ _ _ (by simp) ht.2.2.1)
    · exact readAt_preserves _ _ _ _ hz (readAt_preserves _ _ _ _ (by simp) ht.2.2.2)

theorem readKey_width (t : PrototypeTables) (k : Key) (L : ℕ) (hL : 1≤L) (ht : t.Width L) :
    (readKey t k).result.width≤L := by
  have hz : defaultPoint.width≤L := hL
  cases k with
  | mk family site gap =>
    cases family
    · exact readAt_preserves (fun p : RawPoint => p.width≤L) defaultPoint _ _ hz ht.1
    · exact readAt_preserves (fun p : RawPoint => p.width≤L) defaultPoint _ _ hz ht.2.1
    · exact readAt_preserves (fun p : RawPoint => p.width≤L) defaultPoint _ _ hz
        (readAt_preserves (fun row : List RawPoint => ∀p∈row,p.width≤L) [] _ _ (by simp) ht.2.2.1)
    · exact readAt_preserves (fun p : RawPoint => p.width≤L) defaultPoint _ _ hz
        (readAt_preserves (fun row : List RawPoint => ∀p∈row,p.width≤L) [] _ _ (by simp) ht.2.2.2)

theorem readKey_steps (t : PrototypeTables) (k : Key) (S G L : ℕ)
    (hL : 1≤L) (hs : k.site.length≤L) (hg : k.gap.length≤L) (ht : t.Dimensions S G) :
    (readKey t k).steps≤(S+G+2)*(30*L+30)+4 := by
  have hol := readAt_steps defaultPoint t.ordinaryLeft k.site L hL hs
  have hor := readAt_steps defaultPoint t.ordinaryRight k.site L hL hs
  have hrl := readAt_steps [] t.rankLeft k.site L hL hs
  have hrr := readAt_steps [] t.rankRight k.site L hL hs
  have hll : (readAt [] t.rankLeft k.site).result.length≤G := readAt_preserves _ _ _ _ (by simp) ht.2.2.2.2.1
  have hrl' : (readAt [] t.rankRight k.site).result.length≤G := readAt_preserves _ _ _ _ (by simp) ht.2.2.2.2.2
  have hpl := readAt_steps defaultPoint (readAt [] t.rankLeft k.site).result k.gap L hL hg
  have hpr := readAt_steps defaultPoint (readAt [] t.rankRight k.site).result k.gap L hL hg
  rcases ht with ⟨h1,h2,h3,h4,_,_⟩
  cases h : k.family <;> simp only [readKey,h] <;> nlinarith

theorem readAt_map {α β : Type*} (f : α→β) (default : α) (xs : List α) (ix : Word) :
    f (readAt default xs ix).result=((xs.map f)[value ix]?).getD (f default) := by
  rw [readAt_result,List.getElem?_map]
  cases xs[value ix]? <;> rfl

def decodedKey (t : PrototypeTables) (k : Key) : Point :=
  match k.family with
  | .ordinaryLeft => ((t.ordinaryLeft.map RawPoint.decode)[value k.site]?).getD (0,0)
  | .ordinaryRight => ((t.ordinaryRight.map RawPoint.decode)[value k.site]?).getD (0,0)
  | .rankLeft => (((t.rankLeft.map (List.map RawPoint.decode))[value k.site]?).getD [])[value k.gap]? |>.getD (0,0)
  | .rankRight => (((t.rankRight.map (List.map RawPoint.decode))[value k.site]?).getD [])[value k.gap]? |>.getD (0,0)

theorem readKey_decode (t : PrototypeTables) (k : Key) : (readKey t k).result.decode=decodedKey t k := by
  have hz : defaultPoint.decode=(0,0) := Prod.ext rawZero_decode rawZero_decode
  cases h : k.family <;> simp only [readKey,decodedKey,h]
  · simpa only [hz] using readAt_map RawPoint.decode defaultPoint t.ordinaryLeft k.site
  · simpa only [hz] using readAt_map RawPoint.decode defaultPoint t.ordinaryRight k.site
  · rw [readAt_map RawPoint.decode defaultPoint _ k.gap,
      readAt_map (List.map RawPoint.decode) [] t.rankLeft k.site,hz]
    rfl
  · rw [readAt_map RawPoint.decode defaultPoint _ k.gap,
      readAt_map (List.map RawPoint.decode) [] t.rankRight k.site,hz]
    rfl

theorem prototypeTables_valid (x : PermutationInput) (q W : ℕ) (mu tau : RawRat)
    (hm : mu.Valid) (ht : tau.Valid) : (prototypeTables x q W mu tau).result.Valid := by
  simp only [PrototypeTables.Valid,prototypeTables,mapRun_result,finRangeRun_result]
  constructor
  · intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact prototype_valid _ _ _ _ _ _ _ _ _ hm ht
  constructor
  · intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact prototype_valid _ _ _ _ _ _ _ _ _ hm ht
  constructor
  · intro row hrow p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact prototype_valid _ _ _ _ _ _ _ _ _ hm ht
  · intro row hrow p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact prototype_valid _ _ _ _ _ _ _ _ _ hm ht

theorem prototypeTables_dimensions (x : PermutationInput) (q W : ℕ) (mu tau : RawRat) :
    (prototypeTables x q W mu tau).result.Dimensions (x.n*q) (W-1) := by
  simp [PrototypeTables.Dimensions,prototypeTables,mapRun_result,finRangeRun_result,unaryMul_result]

theorem prototypeTables_width (x : PermutationInput) (q W : ℕ) (mu tau : RawRat)
    (hm : mu.Valid) (ht : tau.Valid) :
    (prototypeTables x q W mu tau).result.Width (prototypeWidth (prototypeInput x.n q W mu tau)) := by
  let L := prototypeInput x.n q W mu tau
  have hS := unaryMul_result x.n q
  have hp (kind : PrototypeKind) (j : Fin (unaryMul x.n q).result) (ell : ℕ) (hell : ell<W ∨ ell=0) :
      (prototype kind (sourceWords x).result x.n q W mu tau j.val ell).result.width≤prototypeWidth L := by
    exact (prototype_resources kind (sourceWords x).result x.n q W mu tau j.val ell L
      (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega) (by have hj := j.isLt; dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega)
      (fun w hw => (sourceWords_width x w hw).trans (by dsimp [L,prototypeInput]; omega))
      hm ht (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)).1
  simp only [PrototypeTables.Width,prototypeTables,mapRun_result,finRangeRun_result]
  constructor
  · intro p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact hp .ordinaryLeft j 0 (by simp)
  constructor
  · intro p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact hp .ordinaryRight j 0 (by simp)
  constructor
  · intro row hrow p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact hp .rankLeft j e.val (Or.inl (by omega))
  · intro row hrow p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact hp .rankRight j e.val (Or.inl (by omega))

theorem finRange_get {n : ℕ} (i : Fin n) : (List.finRange n)[i.val]?=some i := by
  rw [List.getElem?_eq_getElem (by simp)]
  congr 1
  exact Fin.ext (by simp)

def actualTablePoint {S G : ℕ} (g : Q4.Candidate.ProgramField.Prototypes S G)
    (family : Family) (j : Fin S) (e : Fin G) : Point :=
  match family with
  | .ordinaryLeft => g.ordinaryLeft j
  | .ordinaryRight => g.ordinaryRight j
  | .rankLeft => g.rankLeft j e
  | .rankRight => g.rankRight j e

theorem readKey_actual (x : PermutationInput) (q D W B : ℕ) (hq : 0<q) (hW : 2≤W) (hEven : Even B)
    (mu tau : RawRat) (hm : mu.Valid) (ht : tau.Valid)
    (hmu : mu.decode=Q4.Candidate.ComputedGeometry.programScale (Q4.Candidate.ComputedGeometry.macros x.n q D) W)
    (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros x.n q D) W B)
    (family : Family) (site gap : Word) (j : Fin (x.n*q)) (e : Fin (W-1))
    (hs : value site=j.val) (he : value gap=e.val) :
    (readKey (prototypeTables x q W mu tau).result ⟨family,site,gap⟩).result.decode=
      actualTablePoint (Q4.Candidate.ComputedGeometry.prototypeTable
        (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)) family j e := by
  have hd := prototypeTables_decode x q W hq mu tau hm ht
  rw [readKey_decode]
  cases family <;> simp only [decodedKey,actualTablePoint]
  · rw [hd.1]
    simp only [decodedFamily,hs,List.getElem?_map,finRange_get j,Option.map_some,Option.getD_some]
    rw [hmu]
    rfl
  · rw [hd.2.1]
    simp only [decodedFamily,hs,List.getElem?_map,finRange_get j,Option.map_some,Option.getD_some]
    rw [hmu]
    rfl
  · rw [hd.2.2.1]
    simp only [hs,he,List.getElem?_map,finRange_get j,finRange_get e,Option.map_some,Option.getD_some]
    rw [hmu,htau]
    rfl
  · rw [hd.2.2.2]
    simp only [hs,he,List.getElem?_map,finRange_get j,finRange_get e,Option.map_some,Option.getD_some]
    rw [hmu,htau]
    rfl

#print axioms readAt_result
#print axioms readAt_preserves
#print axioms readAt_steps
#print axioms readKey_valid
#print axioms readKey_width
#print axioms readKey_steps
#print axioms readAt_map
#print axioms readKey_decode
#print axioms prototypeTables_valid
#print axioms prototypeTables_dimensions
#print axioms prototypeTables_width
#print axioms finRange_get
#print axioms readKey_actual
end Q4.Candidate.ConstructionBitGeometry
