import Q4.Candidate.ConstructionBitGeometryPlacement

/-! Cached base-only stores and actual binary site reads for the field scan. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProgramGeometry

def baseStore (h : Header) : Run PointStore := ⟨⟨h.originals,h.frames,[]⟩,4⟩

theorem header_baseStore_resources (x : PermutationInput) (q D W B : ℕ) :
    (baseStore (header x q D W B).result).steps=4 ∧
    (baseStore (header x q D W B).result).result.Valid (O:=O x.n q D W) (B:=B) (P:=0) ∧
    (baseStore (header x q D W B).result).result.Width (O:=O x.n q D W) (B:=B) (P:=0)
      (headerPointWidth x.n q D W B) := by
  have hv := header_valid x q D W B
  have hw := header_width x q D W B
  have hbw : pointWidth (headerBaseInput x.n q D W B)≤headerPointWidth x.n q D W B := by
    dsimp only [headerPointWidth]
    omega
  refine ⟨rfl,pointStore_valid_width _ _ (by dsimp only [headerPointWidth]; omega) ?_ ?_ ?_⟩
  · exact fun p hp => ⟨hv.2.2.1 p hp,(hw.1 p hp).trans hbw⟩
  · exact fun p hp => ⟨hv.2.2.2.1 p hp,(hw.2.1 p hp).trans hbw⟩
  · simp only [baseStore,List.not_mem_nil,IsEmpty.forall_iff,implies_true]

theorem header_baseStore_realizes (x : PermutationInput) (q D W B : ℕ) (hW : 2≤W) (hEven : Even B) :
    (baseStore (header x q D W B).result).result.Realizes
      (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation).ys
      (Q4.Candidate.DoubleCapGrid.frameParameter B) (Fin.elim0 : Fin 0→Point) := by
  have hb := header_coordinates x q D W B (by omega)
  intro v
  rcases v with i|(i|i)
  · change (readList zeroPoint (header x q D W B).result.originals i.val).result.decode=_
    rw [readList_decode,hb.1,List.getD_eq_getElem?_getD,List.getElem?_map,finRange_get i]
    rfl
  · change (readList zeroPoint (header x q D W B).result.frames i.val).result.decode=_
    rw [readList_decode,hb.2,List.getD_eq_getElem?_getD,List.getElem?_map,finRange_get i]
    rfl
  · exact Fin.elim0 i

theorem header_baseStore_lengths (x : PermutationInput) (q D W B : ℕ) :
    (baseStore (header x q D W B).result).result.originals.length=O x.n q D W ∧
    (baseStore (header x q D W B).result).result.frames.length=B ∧
    (baseStore (header x q D W B).result).result.length=O x.n q D W+B := by
  have hl := baseParts_lengths (x.n*q) D W B (scales (x.n*q) D W B).result.tau
  simp only [baseStore,header_result,PointStore.length,List.length_nil,hl.1,hl.2,Nat.add_zero]
  exact ⟨True.intro,True.intro,True.intro⟩

structure PrototypeRow where
  ordinaryLeft : RawPoint
  ordinaryRight : RawPoint
  rankLeft : List RawPoint
  rankRight : List RawPoint

def rowRead (h : Header) (site : Word) : Run PrototypeRow :=
  let ol := readAt defaultPoint h.prototypes.ordinaryLeft site
  let or := readAt defaultPoint h.prototypes.ordinaryRight site
  let rl := readAt [] h.prototypes.rankLeft site
  let rr := readAt [] h.prototypes.rankRight site
  ⟨⟨ol.result,or.result,rl.result,rr.result⟩,ol.steps+or.steps+rl.steps+rr.steps+5⟩

def PrototypeRow.Valid (r : PrototypeRow) : Prop :=
  r.ordinaryLeft.Valid ∧ r.ordinaryRight.Valid ∧
  (∀p∈r.rankLeft,p.Valid) ∧ (∀p∈r.rankRight,p.Valid)

def PrototypeRow.Width (r : PrototypeRow) (L : ℕ) : Prop :=
  r.ordinaryLeft.width≤L ∧ r.ordinaryRight.width≤L ∧
  (∀p∈r.rankLeft,p.width≤L) ∧ (∀p∈r.rankRight,p.width≤L)

theorem rowRead_resources (h : Header) (site : Word) (S G K L : ℕ) (hK : 1≤K) (hL : 1≤L)
    (hs : site.length≤K) (hv : h.prototypes.Valid) (hw : h.prototypes.Width L)
    (hd : h.prototypes.Dimensions S G) :
    (rowRead h site).result.Valid ∧ (rowRead h site).result.Width L ∧
    (rowRead h site).result.rankLeft.length≤G ∧ (rowRead h site).result.rankRight.length≤G ∧
    (rowRead h site).steps≤4*S*(30*K+30)+9 := by
  have hzv : defaultPoint.Valid := ⟨rawZero_valid,rawZero_valid⟩
  have hzw : defaultPoint.width≤L := hL
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact readAt_preserves RawPoint.Valid _ _ _ hzv hv.1
  · exact readAt_preserves RawPoint.Valid _ _ _ hzv hv.2.1
  · exact readAt_preserves (fun row : List RawPoint => ∀p∈row,p.Valid) [] _ _ (by simp) hv.2.2.1
  · exact readAt_preserves (fun row : List RawPoint => ∀p∈row,p.Valid) [] _ _ (by simp) hv.2.2.2
  · exact readAt_preserves (fun p : RawPoint => p.width≤L) _ _ _ hzw hw.1
  · exact readAt_preserves (fun p : RawPoint => p.width≤L) _ _ _ hzw hw.2.1
  · exact readAt_preserves (fun row : List RawPoint => ∀p∈row,p.width≤L) [] _ _ (by simp) hw.2.2.1
  · exact readAt_preserves (fun row : List RawPoint => ∀p∈row,p.width≤L) [] _ _ (by simp) hw.2.2.2
  · exact readAt_preserves (fun row : List RawPoint => row.length≤G) [] _ _ (by simp) hd.2.2.2.2.1
  · exact readAt_preserves (fun row : List RawPoint => row.length≤G) [] _ _ (by simp) hd.2.2.2.2.2
  · have h1 := readAt_steps defaultPoint h.prototypes.ordinaryLeft site K hK hs
    have h2 := readAt_steps defaultPoint h.prototypes.ordinaryRight site K hK hs
    have h3 := readAt_steps [] h.prototypes.rankLeft site K hK hs
    have h4 := readAt_steps [] h.prototypes.rankRight site K hK hs
    rcases hd with ⟨a,b,c,d,_,_⟩
    dsimp only [rowRead]
    nlinarith

theorem header_rowRead_decode (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (site : Word) (j : Fin (x.n*q)) (hs : value site=j.val) :
    let g := Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation
    let r := (rowRead (header x q D W B).result site).result
    r.ordinaryLeft.decode=g.prototypes.ordinaryLeft j ∧
    r.ordinaryRight.decode=g.prototypes.ordinaryRight j ∧
    r.rankLeft.map RawPoint.decode=(List.finRange (W-1)).map (g.prototypes.rankLeft j) ∧
    r.rankRight.map RawPoint.decode=(List.finRange (W-1)).map (g.prototypes.rankRight j) := by
  let mu := (scales (x.n*q) D W B).result.mu
  let tau := (scales (x.n*q) D W B).result.tau
  have hv := scales_resources (x.n*q) D W B
  have hd := prototypeTables_decode x q W hq mu tau hv.2.1 hv.2.2.1
  have hmu : mu.decode=Q4.Candidate.ComputedGeometry.programScale (Q4.Candidate.ComputedGeometry.macros x.n q D) W :=
    (scales_decode x.n q D W B).2.2.1
  have htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros x.n q D) W B :=
    (scales_decode x.n q D W B).2.2.2
  dsimp only
  rw [header_result]
  change (readAt defaultPoint (prototypeTables x q W mu tau).result.ordinaryLeft site).result.decode=_ ∧
    (readAt defaultPoint (prototypeTables x q W mu tau).result.ordinaryRight site).result.decode=_ ∧
    (readAt [] (prototypeTables x q W mu tau).result.rankLeft site).result.map RawPoint.decode=_ ∧
    (readAt [] (prototypeTables x q W mu tau).result.rankRight site).result.map RawPoint.decode=_
  rw [readAt_map RawPoint.decode,readAt_map RawPoint.decode,
    readAt_map (List.map RawPoint.decode),readAt_map (List.map RawPoint.decode)]
  rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2]
  simp only [decodedFamily,hs,List.getElem?_map,finRange_get j,Option.map_some,Option.getD_some]
  constructor
  · rw [hmu]; rfl
  constructor
  · rw [hmu]; rfl
  constructor
  · apply List.map_congr_left
    intro e _
    rw [hmu,htau]
    rfl
  · apply List.map_congr_left
    intro e _
    rw [hmu,htau]
    rfl

theorem header_rowRead_resources (x : PermutationInput) (q D W B : ℕ) (site : Word)
    (K : ℕ) (hK : 1≤K) (hs : site.length≤K) :
    (rowRead (header x q D W B).result site).result.Valid ∧
    (rowRead (header x q D W B).result site).result.Width (headerPointWidth x.n q D W B) ∧
    (rowRead (header x q D W B).result site).result.rankLeft.length≤W-1 ∧
    (rowRead (header x q D W B).result site).result.rankRight.length≤W-1 ∧
    (rowRead (header x q D W B).result site).steps≤4*(x.n*q)*(30*K+30)+9 := by
  have hv := (header_valid x q D W B).2.2.2.2
  have hw := (header_width x q D W B).2.2
  have hh : prototypeWidth (headerPrototypeInput x.n q D W B)≤headerPointWidth x.n q D W B := by
    dsimp only [headerPointWidth]
    omega
  exact rowRead_resources _ site (x.n*q) (W-1) K (headerPointWidth x.n q D W B)
    hK (by dsimp only [headerPointWidth]; omega) hs hv
    ⟨fun p hp => (hw.1 p hp).trans hh,fun p hp => (hw.2.1 p hp).trans hh,
      fun row hr p hp => (hw.2.2.1 row hr p hp).trans hh,
      fun row hr p hp => (hw.2.2.2 row hr p hp).trans hh⟩
    (header_dimensions x q D W B)
#print axioms header_baseStore_resources
#print axioms header_baseStore_realizes
#print axioms header_baseStore_lengths
#print axioms rowRead_resources
#print axioms header_rowRead_decode
#print axioms header_rowRead_resources
end Q4.Candidate.ConstructionBitGeometry
