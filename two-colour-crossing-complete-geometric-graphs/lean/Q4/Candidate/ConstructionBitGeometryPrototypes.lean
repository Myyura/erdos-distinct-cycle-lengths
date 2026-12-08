import Q4.Candidate.ConstructionBitGeometryPermutation

/-! The four concrete prototype families, generated from an explicit source
permutation word table and the computed geometric scales. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryExpression
open Q4.Candidate.GeometryBitExpressions Q4.Candidate.EncodedReduction
open Q4.Candidate.ConvexSeparation Q4.Candidate.RankGap Q4.Candidate.SourceChordGeometry
open Q4.Candidate.OriginalVertexLayout

inductive PrototypeKind where
  | ordinaryLeft | ordinaryRight | rankLeft | rankRight
  deriving DecidableEq, Repr

def pointFormula (fx fy : Formula) (xs : List RawRat) : Run RawPoint :=
  let x := formula fx xs
  let y := formula fy xs
  ⟨(x.result,y.result),x.steps+y.steps+3⟩

theorem pointFormula_valid (fx fy : Formula) (xs : List RawRat) (hv : ∀x∈xs,x.Valid) :
    (pointFormula fx fy xs).result.Valid := ⟨formula_valid _ _ hv,formula_valid _ _ hv⟩

theorem pointFormula_decode (fx fy : Formula) (xs : List RawRat) (hv : ∀x∈xs,x.Valid) :
    (pointFormula fx fy xs).result.decode=(semantics xs (code fx),semantics xs (code fy)) := by
  exact Prod.ext (formula_decode _ _ hv) (formula_decode _ _ hv)

def prototypeCore (kind : PrototypeKind) (a b tau w mu ell : RawRat) : Run RawPoint :=
  match kind with
  | .ordinaryLeft => pointFormula .ordinaryX .ordinaryY [a,mu]
  | .ordinaryRight => pointFormula .ordinaryX .ordinaryY [b,mu]
  | .rankLeft => pointFormula .leftRankX .leftRankY [a,b,tau,w,mu,ell]
  | .rankRight => pointFormula .rightRankX .rightRankY [a,b,tau,w,mu,ell]

def prototypeMeaning (kind : PrototypeKind) (a b tau w mu ell : ℚ) : Point :=
  match kind with
  | .ordinaryLeft => ordinary a mu
  | .ordinaryRight => ordinary b mu
  | .rankLeft => leftRank a b tau w mu ell
  | .rankRight => rightRank a b tau w mu ell

theorem prototypeCore_valid (kind : PrototypeKind) (a b tau w mu ell : RawRat)
    (ha : a.Valid) (hb : b.Valid) (ht : tau.Valid) (hw : w.Valid) (hm : mu.Valid) (he : ell.Valid) :
    (prototypeCore kind a b tau w mu ell).result.Valid := by
  cases kind <;> apply pointFormula_valid <;> simp [ha,hb,ht,hw,hm,he]

theorem prototypeCore_decode (kind : PrototypeKind) (a b tau w mu ell : RawRat)
    (ha : a.Valid) (hb : b.Valid) (ht : tau.Valid) (hw : w.Valid) (hm : mu.Valid) (he : ell.Valid) :
    (prototypeCore kind a b tau w mu ell).result.decode=
      prototypeMeaning kind a.decode b.decode tau.decode w.decode mu.decode ell.decode := by
  cases kind <;> simp only [prototypeCore,prototypeMeaning]
  · rw [pointFormula_decode _ _ _ (by simp [ha,hm]),code,code,ordinaryX_semantics,ordinaryY_semantics]
    simp [semantics]
  · rw [pointFormula_decode _ _ _ (by simp [hb,hm]),code,code,ordinaryX_semantics,ordinaryY_semantics]
    simp [semantics]
  · rw [pointFormula_decode _ _ _ (by simp [ha,hb,ht,hw,hm,he]),code,code,leftRankX_semantics,leftHeight_semantics]
    simp [semantics,leftRank]
  · rw [pointFormula_decode _ _ _ (by simp [ha,hb,ht,hw,hm,he]),code,code,rightRankX_semantics,rightHeight_semantics]
    simp [semantics,rightRank]

def prototype (kind : PrototypeKind) (ws : List Word) (n q W : ℕ) (mu tau : RawRat) (j ell : ℕ) : Run RawPoint :=
  let count := unaryMul n q
  let s := natural count.result
  let k := natural j
  let p := partner ws n q j
  let a := macroWord false s.result k.result
  let b := macroWord true s.result (naturalRaw p.result)
  let w := natural W
  let e := natural ell
  let out := prototypeCore kind a.result b.result tau w.result mu e.result
  ⟨out.result,count.steps+s.steps+k.steps+p.steps+a.steps+b.steps+w.steps+e.steps+out.steps+12⟩

theorem prototype_valid (kind : PrototypeKind) (ws : List Word) (n q W : ℕ) (mu tau : RawRat) (j ell : ℕ)
    (hm : mu.Valid) (ht : tau.Valid) : (prototype kind ws n q W mu tau j ell).result.Valid := by
  apply prototypeCore_valid
  · apply formula_valid
    simp [start_valid,natural_valid]
  · apply formula_valid
    simp [start_valid,natural_valid,naturalRaw_valid]
  · exact ht
  · exact natural_valid W
  · exact hm
  · exact natural_valid ell

theorem prototype_decode (kind : PrototypeKind) (x : PermutationInput) (q W : ℕ) (hq : 0<q)
    (mu tau : RawRat) (hm : mu.Valid) (ht : tau.Valid) (j : Fin (x.n*q)) (ell : ℕ) :
    (prototype kind (sourceWords x).result x.n q W mu tau j.val ell).result.decode=
      prototypeMeaning kind (macroParameter x.n q (-3/4) j.val)
        (macroParameter x.n q (5/8) (latePhysical x.permutation j).val)
        tau.decode W mu.decode ell := by
  let s := natural (unaryMul x.n q).result
  let p := partner (sourceWords x).result x.n q j.val
  let a := macroWord false s.result (natural j.val).result
  let b := macroWord true s.result (naturalRaw p.result)
  have hsv : s.result.Valid := natural_valid _
  have ha : a.result.Valid := by apply formula_valid; simp [start_valid,natural_valid,hsv]
  have hb : b.result.Valid := by apply formula_valid; simp [start_valid,naturalRaw_valid,hsv]
  have ha' := macroWord_decode false s.result (natural j.val).result (natural_valid _) (natural_valid _)
  have hb' := macroWord_decode true s.result (naturalRaw p.result) (natural_valid _) (naturalRaw_valid _)
  have hs : s.result.decode=(x.n*q:ℕ) := by simp [s,natural_decode,unaryMul_result]
  have hp : value p.result=(latePhysical x.permutation j).val := partner_value x q hq j
  change (prototypeCore kind a.result b.result tau (natural W).result mu (natural ell).result).result.decode=_
  rw [prototypeCore_decode _ _ _ _ _ _ _ ha hb ht (natural_valid _) hm (natural_valid _),ha',hb',hs,
    natural_decode,natural_decode,natural_decode,naturalRaw_decode,hp]
  rfl

structure PrototypeTables where
  ordinaryLeft : List RawPoint
  ordinaryRight : List RawPoint
  rankLeft : List (List RawPoint)
  rankRight : List (List RawPoint)
  deriving Repr

def prototypeTables (x : PermutationInput) (q W : ℕ) (mu tau : RawRat) : Run PrototypeTables :=
  let count := unaryMul x.n q
  let js := finRangeRun count.result
  let es := finRangeRun (W-1)
  let ws := sourceWords x
  let ol := mapRun (fun j => prototype .ordinaryLeft ws.result x.n q W mu tau j.val 0) js.result
  let orr := mapRun (fun j => prototype .ordinaryRight ws.result x.n q W mu tau j.val 0) js.result
  let rl := mapRun (fun j => mapRun (fun e => prototype .rankLeft ws.result x.n q W mu tau j.val e.val) es.result) js.result
  let rr := mapRun (fun j => mapRun (fun e => prototype .rankRight ws.result x.n q W mu tau j.val e.val) es.result) js.result
  ⟨⟨ol.result,orr.result,rl.result,rr.result⟩,
    count.steps+js.steps+es.steps+ws.steps+ol.steps+orr.steps+rl.steps+rr.steps+W+12⟩

def decodedFamily (kind : PrototypeKind) (x : PermutationInput) (q W : ℕ) (mu tau : RawRat) (ell : ℕ) : List Point :=
  (List.finRange (x.n*q)).map (fun j => prototypeMeaning kind (macroParameter x.n q (-3/4) j.val)
    (macroParameter x.n q (5/8) (latePhysical x.permutation j).val) tau.decode W mu.decode ell)

theorem prototypeTables_decode (x : PermutationInput) (q W : ℕ) (hq : 0<q) (mu tau : RawRat)
    (hm : mu.Valid) (ht : tau.Valid) :
    ((prototypeTables x q W mu tau).result.ordinaryLeft.map RawPoint.decode=decodedFamily .ordinaryLeft x q W mu tau 0) ∧
    ((prototypeTables x q W mu tau).result.ordinaryRight.map RawPoint.decode=decodedFamily .ordinaryRight x q W mu tau 0) ∧
    ((prototypeTables x q W mu tau).result.rankLeft.map (List.map RawPoint.decode)=
      (List.finRange (x.n*q)).map (fun j => (List.finRange (W-1)).map (fun e =>
        prototypeMeaning .rankLeft (macroParameter x.n q (-3/4) j.val)
          (macroParameter x.n q (5/8) (latePhysical x.permutation j).val) tau.decode W mu.decode e.val))) ∧
    ((prototypeTables x q W mu tau).result.rankRight.map (List.map RawPoint.decode)=
      (List.finRange (x.n*q)).map (fun j => (List.finRange (W-1)).map (fun e =>
        prototypeMeaning .rankRight (macroParameter x.n q (-3/4) j.val)
          (macroParameter x.n q (5/8) (latePhysical x.permutation j).val) tau.decode W mu.decode e.val))) := by
  simp only [prototypeTables,mapRun_result,finRangeRun_result,List.map_map,Function.comp_def,decodedFamily]
  have hmj : ∀kind ell,
      (List.finRange (unaryMul x.n q).result).map (fun j =>
        (prototype kind (sourceWords x).result x.n q W mu tau j.val ell).result.decode)=
      (List.finRange (x.n*q)).map (fun j => prototypeMeaning kind (macroParameter x.n q (-3/4) j.val)
        (macroParameter x.n q (5/8) (latePhysical x.permutation j).val) tau.decode W mu.decode ell) := by
    intro kind ell
    have hh := congrArg (fun k => (List.finRange k).map (fun j =>
      (prototype kind (sourceWords x).result x.n q W mu tau j.val ell).result.decode)) (unaryMul_result x.n q)
    rw [hh]
    simp only [prototype_decode kind x q W hq mu tau hm ht]
  refine ⟨hmj .ordinaryLeft 0,hmj .ordinaryRight 0,?_,?_⟩
  · have hh := congrArg (fun k => (List.finRange k).map (fun j => (List.finRange (W-1)).map (fun e =>
      (prototype .rankLeft (sourceWords x).result x.n q W mu tau j.val e.val).result.decode))) (unaryMul_result x.n q)
    rw [hh]
    simp only [prototype_decode .rankLeft x q W hq mu tau hm ht]
  · have hh := congrArg (fun k => (List.finRange k).map (fun j => (List.finRange (W-1)).map (fun e =>
      (prototype .rankRight (sourceWords x).result x.n q W mu tau j.val e.val).result.decode))) (unaryMul_result x.n q)
    rw [hh]
    simp only [prototype_decode .rankRight x q W hq mu tau hm ht]

#print axioms pointFormula_valid
#print axioms pointFormula_decode
#print axioms prototypeCore_valid
#print axioms prototypeCore_decode
#print axioms prototype_valid
#print axioms prototype_decode
#print axioms prototypeTables_decode
end Q4.Candidate.ConstructionBitGeometry
