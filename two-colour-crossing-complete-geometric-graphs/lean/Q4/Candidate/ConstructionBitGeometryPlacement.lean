import Q4.Candidate.ConstructionBitGeometryHeader
import Q4.Candidate.ConstructionBitCopies
import Q4.Candidate.ConstructionBitBaselineGeometry
import Q4.Candidate.EffectiveReduction

/-! The cached source geometry, actual ordered copy expansion and actual grid
insertion are joined here. No decoded rational coordinate is an executable leaf. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ProgramCount
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProgramField
open Q4.Candidate.ProgramGeometry Q4.Candidate.CompleteDrawing
set_option maxRecDepth 4096

def place (h : Header) (keys : List Key) : Run PointStore :=
  let b := appendRun h.originals h.frames
  let ps := ConstructionBitCopies.run h.prototypes keys
  let out := ConstructionBitPlacement.run b.result ps.result
  ⟨⟨h.originals,h.frames,out.result.getD []⟩,b.steps+ps.steps+out.steps+5⟩

theorem placement_getD_decode (base proto : List RawPoint)
    (hb : ∀p∈base,p.Valid) (hp : ∀p∈proto,p.Valid)
    (hnd : (base.map RawPoint.decode).Nodup) :
    ((ConstructionBitPlacement.run base proto).result.getD []).map RawPoint.decode=
      (EffectiveInsertion.batch (base.length+proto.length)
        (Q4.Candidate.OrientationPreservation.constructionRadius
          (base.map RawPoint.decode).toFinset (proto.map RawPoint.decode).toFinset)
        (base.map RawPoint.decode).toFinset (proto.map RawPoint.decode)).1.getD [] := by
  have hd := congrArg (fun a : Option (List Point) => a.getD [])
    (ConstructionBitPlacement.run_decode base proto hb hp hnd)
  cases h : (ConstructionBitPlacement.run base proto).result <;> simpa [h] using hd

theorem place_programs_decode (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey) :
    (place (header x q D W B).result keys).result.programs.map RawPoint.decode=
      EffectivePlacement.outputList (Q4.Candidate.ComputedGeometry.fixedBase x.n q D W B)
        (Q4.Candidate.ProgramField.prototype d (Q4.Candidate.ComputedGeometry.prototypeTable
          (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)))
        (EffectivePlacement.labelEquiv d (W-1)) := by
  let h := (header x q D W B).result
  let bs := h.originals++h.frames
  let ps := (ConstructionBitCopies.run h.prototypes keys).result
  let f := Q4.Candidate.ProgramField.prototype d (Q4.Candidate.ComputedGeometry.prototypeTable
    (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation))
  let e := EffectivePlacement.labelEquiv d (W-1)
  have hv := header_valid x q D W B
  have hb := header_base x q D W B hW
  have hbvalid : ∀p∈bs,p.Valid := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hv.2.2.1 p hp
    · exact hv.2.2.2.1 p hp
  have hpvalid : ∀p∈ps,p.Valid := by
    intro p hp
    change p∈(ConstructionBitCopies.run h.prototypes keys).result at hp
    rw [ConstructionBitCopies.run,mapRun_result] at hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact readKey_valid h.prototypes k hv.2.2.2.2
  have hpdecode : ps.map RawPoint.decode=EffectivePlacement.prototypeList f e := by
    dsimp only [ps,h]
    rw [header_result]
    exact ConstructionBitCopies.run_decode x q D W B hq hW hEven _ _
      (scales_resources (x.n*q) D W B).2.1 (scales_resources (x.n*q) D W B).2.2.1
      (scales_decode x.n q D W B).2.2.1 (scales_decode x.n q D W B).2.2.2 d keys hkeys
  have hbdecode : (bs.map RawPoint.decode).toFinset=Q4.Candidate.ComputedGeometry.fixedBase x.n q D W B := hb.1
  have hbnd : (bs.map RawPoint.decode).Nodup := hb.2.1
  have hblen : bs.length=(Q4.Candidate.ComputedGeometry.fixedBase x.n q D W B).card := by
    rw [←hbdecode,List.toFinset_card_of_nodup hbnd,List.length_map]
  have hplen : ps.length=Fintype.card (Label d (W-1)) := by
    have hh := congrArg List.length hpdecode
    simpa only [List.length_map,EffectivePlacement.prototypeList_length] using hh
  have hh := placement_getD_decode bs ps hbvalid hpvalid hbnd
  rw [hpdecode,hbdecode,hblen,hplen,EffectivePlacement.prototypeList_toFinset] at hh
  simpa only [place,appendRun_result,EffectivePlacement.outputList] using hh

theorem readList_decode (xs : List RawPoint) (i : ℕ) :
    (readList zeroPoint xs i).result.decode=(xs.map RawPoint.decode).getD i (0,0) := by
  rw [readList_result,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases xs[i]?
  · exact Prod.ext rawZero_decode rawZero_decode
  · rfl

theorem place_realizes (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey) :
    (place (header x q D W B).result keys).result.Realizes
      (Q4.Candidate.ComputedGeometry.parameter x.n q D W B)
      (Q4.Candidate.DoubleCapGrid.frameParameter B)
      (Q4.Candidate.EffectiveReduction.programPoints d _
        (EffectivePlacement.placement x.n q D W B hW hEven x.permutation d)) := by
  have hb := header_coordinates x q D W B (by omega)
  have hp := place_programs_decode x q D W B hq hW hEven d keys hkeys
  intro v
  rcases v with i|(i|i)
  · change (readList zeroPoint (header x q D W B).result.originals i.val).result.decode=_
    rw [readList_decode,hb.1,List.getD_eq_getElem?_getD,List.getElem?_map,finRange_get i]
    rfl
  · change (readList zeroPoint (header x q D W B).result.frames i.val).result.decode=_
    rw [readList_decode,hb.2,List.getD_eq_getElem?_getD,List.getElem?_map,finRange_get i]
    rfl
  · change (readList zeroPoint (place (header x q D W B).result keys).result.programs i.val).result.decode=_
    rw [readList_decode,hp]
    simp only [CompleteDrawing.point,CompleteDrawing.tag,ConvexSeparation.Vertex.point,
      Q4.Candidate.EffectiveReduction.programPoints,EffectivePlacement.placement,
      EffectivePlacement.points,Equiv.apply_symm_apply]

theorem place_coordinates (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey)
    (i : Fin (O x.n q D W+B+Fintype.card (Label d (W-1)))) :
    (pointRead (place (header x q D W B).result keys).result
      ((Q4.Candidate.CompleteInput.vertexEquiv _ _ _).symm i)).result.decode=
      Q4.Candidate.EffectiveReduction.coordinates x.n q D W B hW hEven x.permutation d i :=
  place_realizes x q D W B hq hW hEven d keys hkeys _

theorem readList_preserves {α : Type*} (P : α→Prop) (default : α) (xs : List α) (i : ℕ)
    (hd : P default) (hx : ∀x∈xs,P x) : P (readList default xs i).result := by
  induction xs generalizing i with
  | nil => exact hd
  | cons x xs ih =>
    cases i with
    | zero => exact hx x (by simp)
    | succ i => exact ih i (fun y hy => hx y (by simp [hy]))

theorem pointStore_valid_width {O B P : ℕ} (s : PointStore) (L : ℕ) (hL : 1≤L)
    (ho : ∀p∈s.originals,p.Valid ∧ p.width≤L)
    (hb : ∀p∈s.frames,p.Valid ∧ p.width≤L)
    (hp : ∀p∈s.programs,p.Valid ∧ p.width≤L) :
    s.Valid (O:=O) (B:=B) (P:=P) ∧ s.Width (O:=O) (B:=B) (P:=P) L := by
  have hz : zeroPoint.Valid ∧ zeroPoint.width≤L := ⟨⟨rawZero_valid,rawZero_valid⟩,hL⟩
  have all (v : CompleteDrawing.Vertex O B P) : (pointRead s v).result.Valid ∧ (pointRead s v).result.width≤L := by
    rcases v with i|(i|i)
    · exact readList_preserves (fun p : RawPoint => p.Valid ∧ p.width≤L) zeroPoint _ _ hz ho
    · exact readList_preserves (fun p : RawPoint => p.Valid ∧ p.width≤L) zeroPoint _ _ hz hb
    · exact readList_preserves (fun p : RawPoint => p.Valid ∧ p.width≤L) zeroPoint _ _ hz hp
  exact ⟨fun v => (all v).1,fun v => (all v).2⟩

def placeBudget (O B P S G K L : ℕ) : ℕ :=
  O+P*((S+G+2)*(30*K+30)+6)+ConstructionBitPlacement.totalBudget (O+B) P L+7

def placeWidth (O B P L : ℕ) : ℕ := L+ConstructionBitPlacement.outputWidth (O+B) P L

theorem place_resources {O B P : ℕ} (h : Header) (keys : List Key) (S G K L : ℕ)
    (hK : 1≤K) (hL : 1≤L)
    (ho : ∀p∈h.originals,p.Valid ∧ p.width≤L)
    (hb : ∀p∈h.frames,p.Valid ∧ p.width≤L)
    (hv : h.prototypes.Valid) (hw : h.prototypes.Width L) (hd : h.prototypes.Dimensions S G)
    (hk : ∀k∈keys,k.width≤K) :
    (place h keys).steps≤placeBudget h.originals.length h.frames.length keys.length S G K L ∧
    (place h keys).result.Valid (O:=O) (B:=B) (P:=P) ∧
    (place h keys).result.Width (O:=O) (B:=B) (P:=P)
      (placeWidth h.originals.length h.frames.length keys.length L) := by
  let bs := h.originals++h.frames
  let ps := ConstructionBitCopies.run h.prototypes keys
  let out := ConstructionBitPlacement.run bs ps.result
  have hc := ConstructionBitCopies.run_resources h.prototypes keys S G K L hK hL hv hw hd hk
  have hbv : ∀p∈bs,p.Valid := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact (ho p hp).1
    · exact (hb p hp).1
  have hbw : ∀p∈bs,p.width≤L := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact (ho p hp).2
    · exact (hb p hp).2
  have hr := ConstructionBitPlacement.run_resources bs ps.result L hL hbv hc.2.1 hbw hc.2.2.1
  have hlen : bs.length=h.originals.length+h.frames.length := List.length_append
  have hplen : ps.result.length=keys.length := hc.1
  have hrsteps := hr.1
  rw [hlen,hplen] at hrsteps
  change out.steps≤ConstructionBitPlacement.totalBudget (h.originals.length+h.frames.length) keys.length L at hrsteps
  have hps : ∀p∈out.result.getD [],p.Valid ∧
      p.width≤ConstructionBitPlacement.outputWidth bs.length ps.result.length L := by
    cases hout : out.result with
    | none => simp only [Option.getD_none,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    | some pts =>
      have hpts := hr.2 pts hout
      intro p hp
      simp only [Option.getD_some] at hp
      exact ⟨hpts.1 p hp,hpts.2 p hp⟩
  rw [hlen,hplen] at hps
  have hsmall : L≤placeWidth h.originals.length h.frames.length keys.length L := by
    dsimp only [placeWidth]
    omega
  refine ⟨?_,pointStore_valid_width (place h keys).result
    (placeWidth h.originals.length h.frames.length keys.length L) (hL.trans hsmall) ?_ ?_ ?_⟩
  · have hcs : ps.steps≤keys.length*((S+G+2)*(30*K+30)+6)+1 := hc.2.2.2
    simp only [place,appendRun_result]
    change (appendRun h.originals h.frames).steps+ps.steps+out.steps+5≤_
    rw [appendRun_steps]
    dsimp only [placeBudget]
    omega
  · exact fun p hp => ⟨(ho p hp).1,(ho p hp).2.trans hsmall⟩
  · exact fun p hp => ⟨(hb p hp).1,(hb p hp).2.trans hsmall⟩
  · intro p hp
    simp only [place,appendRun_result] at hp
    have hh := hps p hp
    exact ⟨hh.1,hh.2.trans (by dsimp only [placeWidth]; omega)⟩

def headerPointWidth (n q D W B : ℕ) : ℕ :=
  pointWidth (headerBaseInput n q D W B)+prototypeWidth (headerPrototypeInput n q D W B)+1

theorem place_header_resources {O' B' P' : ℕ} (x : PermutationInput) (q D W B : ℕ) (keys : List Key)
    (K : ℕ) (hK : 1≤K) (hk : ∀k∈keys,k.width≤K) :
    (place (header x q D W B).result keys).steps≤
      placeBudget (O x.n q D W) B keys.length (x.n*q) (W-1) K (headerPointWidth x.n q D W B) ∧
    (place (header x q D W B).result keys).result.Valid (O:=O') (B:=B') (P:=P') ∧
    (place (header x q D W B).result keys).result.Width (O:=O') (B:=B') (P:=P')
      (placeWidth (O x.n q D W) B keys.length (headerPointWidth x.n q D W B)) := by
  have hv := header_valid x q D W B
  have hw := header_width x q D W B
  have hbw : pointWidth (headerBaseInput x.n q D W B)≤headerPointWidth x.n q D W B := by
    dsimp only [headerPointWidth]
    omega
  have hpw : prototypeWidth (headerPrototypeInput x.n q D W B)≤headerPointWidth x.n q D W B := by
    dsimp only [headerPointWidth]
    omega
  have h := place_resources (O:=O') (B:=B') (P:=P') (header x q D W B).result keys (x.n*q) (W-1) K
    (headerPointWidth x.n q D W B) hK (by dsimp only [headerPointWidth]; omega)
    (fun p hp => ⟨hv.2.2.1 p hp,(hw.1 p hp).trans hbw⟩)
    (fun p hp => ⟨hv.2.2.2.1 p hp,(hw.2.1 p hp).trans hbw⟩) hv.2.2.2.2
    ⟨fun p hp => (hw.2.2.1 p hp).trans hpw,fun p hp => (hw.2.2.2.1 p hp).trans hpw,
      fun row hr p hp => (hw.2.2.2.2.1 row hr p hp).trans hpw,
      fun row hr p hp => (hw.2.2.2.2.2 row hr p hp).trans hpw⟩
    (header_dimensions x q D W B) hk
  have hl := baseParts_lengths (x.n*q) D W B (scales (x.n*q) D W B).result.tau
  have ho : (header x q D W B).result.originals.length=O x.n q D W := by rw [header_result]; exact hl.1
  have hb : (header x q D W B).result.frames.length=B := by rw [header_result]; exact hl.2
  simpa only [ho,hb] using h

theorem place_lengths (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey) :
    (place (header x q D W B).result keys).result.originals.length=O x.n q D W ∧
    (place (header x q D W B).result keys).result.frames.length=B ∧
    (place (header x q D W B).result keys).result.programs.length=Fintype.card (Label d (W-1)) ∧
    keys.length=Fintype.card (Label d (W-1)) := by
  have hb := header_base x q D W B hW
  have hp := place_programs_decode x q D W B hq hW hEven d keys hkeys
  have hout := EffectivePlacement.outputList_correct
    (Q4.Candidate.ComputedGeometry.fixedBase x.n q D W B)
    (Q4.Candidate.ProgramField.prototype d (Q4.Candidate.ComputedGeometry.prototypeTable
      (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)))
    (EffectivePlacement.labelEquiv d (W-1))
    (Q4.Candidate.OriginalVertexLayout.fixedBase_general_position x.n q D W B hW)
    (by simpa only [Q4.Candidate.ComputedGeometry.prototypeTable_eq,Q4.Candidate.ComputedGeometry.geometries_eq]
      using Q4.Candidate.ProgramGeometry.prototype_below x.n q D W B hW hEven x.permutation d)
  have hplen := congrArg List.length hp
  rw [List.length_map,hout.1] at hplen
  have hk := congrArg List.length hkeys
  simp only [List.length_map,ComputedRecipe.labels_length] at hk
  exact ⟨hb.2.2.1,hb.2.2.2,hplen,hk⟩

def flatten (s : PointStore) : Run (List RawPoint) :=
  let b := appendRun s.originals s.frames
  let out := appendRun b.result s.programs
  ⟨out.result,b.steps+out.steps+2⟩

theorem flatten_result (s : PointStore) :
    (flatten s).result=(s.originals++s.frames)++s.programs := by
  simp only [flatten,appendRun_result]

theorem flatten_steps (s : PointStore) :
    (flatten s).steps=2*s.originals.length+s.frames.length+4 := by
  simp only [flatten,appendRun_steps,appendRun_result,List.length_append]
  omega

theorem flatten_read {O B P : ℕ} (s : PointStore)
    (ho : s.originals.length=O) (hb : s.frames.length=B) (v : CompleteDrawing.Vertex O B P) :
    ((flatten s).result.map RawPoint.decode).getD
      (Q4.Candidate.CompleteInput.vertexEquiv O B P v).val (0,0)=(pointRead s v).result.decode := by
  rw [flatten_result,List.map_append,List.map_append,Q4.Candidate.CompleteInput.vertexEquiv_val]
  rcases v with i|(i|i)
  · simp only [CompleteDrawing.vertexIndex,pointRead]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_append,List.length_map,ho,hb]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_map,ho]; exact i.isLt),readList_decode]
  · simp only [CompleteDrawing.vertexIndex,pointRead]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_append,List.length_map,ho,hb]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_map,ho]; omega),readList_decode]
    simp only [List.length_map,ho,Nat.add_sub_cancel_left]
  · simp only [CompleteDrawing.vertexIndex,pointRead]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append,List.length_map,ho,hb]; omega),readList_decode]
    simp only [List.length_append,List.length_map,ho,hb,Nat.add_sub_cancel_left]

theorem flatten_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (ho : s.originals.length=O) (hb : s.frames.length=B) (hp : s.programs.length=P)
    (hr : s.Realizes ys ts rs) :
    (flatten s).result.map RawPoint.decode=List.ofFn (Q4.Candidate.CompleteInput.finCoordinates ys ts rs) := by
  apply List.ext_get
  · simp only [List.length_map,flatten_result,List.length_append,ho,hb,hp,List.length_ofFn]
  · intro i hi hj
    have hin : i<O+B+P := by simpa only [List.length_ofFn] using hj
    let v := (Q4.Candidate.CompleteInput.vertexEquiv O B P).symm ⟨i,hin⟩
    have hh := flatten_read s ho hb v
    rw [hr] at hh
    simp only [v,Equiv.apply_symm_apply] at hh
    rw [List.getD_eq_get _ _ ⟨i,hi⟩] at hh
    exact hh.trans (by simp only [List.get_ofFn,Q4.Candidate.CompleteInput.finCoordinates]; rfl)

theorem flatten_place_decode (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey) :
    (flatten (place (header x q D W B).result keys).result).result.map RawPoint.decode=
      List.ofFn (Q4.Candidate.EffectiveReduction.coordinates x.n q D W B hW hEven x.permutation d) := by
  have hl := place_lengths x q D W B hq hW hEven d keys hkeys
  exact flatten_decode _ _ _ _ hl.1 hl.2.1 hl.2.2.1
    (place_realizes x q D W B hq hW hEven d keys hkeys)

theorem readList_get (xs : List RawPoint) (i : Fin xs.length) :
    (readList zeroPoint xs i.val).result=xs.get i := by
  rw [readList_result,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

theorem flatten_valid_width {O B P : ℕ} (s : PointStore) (L : ℕ)
    (ho : s.originals.length=O) (hb : s.frames.length=B) (hp : s.programs.length=P)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    ∀p∈(flatten s).result,p.Valid ∧ p.width≤L := by
  intro p hmem
  rw [flatten_result] at hmem
  rcases List.mem_append.mp hmem with hmem|hmem
  · rcases List.mem_append.mp hmem with hmem|hmem
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      let v : CompleteDrawing.Vertex O B P := .inl ⟨i.val,by rw [←ho]; exact i.isLt⟩
      have he : (pointRead s v).result=p := (readList_get s.originals i).trans hi
      rw [←he]
      exact ⟨hv v,hw v⟩
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      let v : CompleteDrawing.Vertex O B P := .inr (.inl ⟨i.val,by rw [←hb]; exact i.isLt⟩)
      have he : (pointRead s v).result=p := (readList_get s.frames i).trans hi
      rw [←he]
      exact ⟨hv v,hw v⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    let v : CompleteDrawing.Vertex O B P := .inr (.inr ⟨i.val,by rw [←hp]; exact i.isLt⟩)
    have he : (pointRead s v).result=p := (readList_get s.programs i).trans hi
    rw [←he]
    exact ⟨hv v,hw v⟩

theorem flatten_place_resources (x : PermutationInput) (q D W B : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey)
    (K : ℕ) (hK : 1≤K) (hk : ∀k∈keys,k.width≤K) :
    (flatten (place (header x q D W B).result keys).result).steps=2*O x.n q D W+B+4 ∧
    (flatten (place (header x q D W B).result keys).result).result.length=
      O x.n q D W+B+Fintype.card (Label d (W-1)) ∧
    ∀p∈(flatten (place (header x q D W B).result keys).result).result,
      p.Valid ∧ p.width≤placeWidth (O x.n q D W) B keys.length (headerPointWidth x.n q D W B) := by
  have hl := place_lengths x q D W B hq hW hEven d keys hkeys
  have hr := place_header_resources (O':=O x.n q D W) (B':=B) (P':=Fintype.card (Label d (W-1)))
    x q D W B keys K hK hk
  refine ⟨?_,?_,flatten_valid_width _ _ hl.1 hl.2.1 hl.2.2.1 hr.2.1 hr.2.2⟩
  · rw [flatten_steps,hl.1,hl.2.1]
  · simp only [flatten_result,List.length_append,hl.1,hl.2.1,hl.2.2.1]

#print axioms placement_getD_decode
#print axioms place_programs_decode
#print axioms readList_decode
#print axioms place_realizes
#print axioms place_coordinates
#print axioms readList_preserves
#print axioms pointStore_valid_width
#print axioms place_resources
#print axioms place_header_resources
#print axioms place_lengths
#print axioms flatten_result
#print axioms flatten_steps
#print axioms flatten_read
#print axioms flatten_decode
#print axioms flatten_place_decode
#print axioms readList_get
#print axioms flatten_valid_width
#print axioms flatten_place_resources
end Q4.Candidate.ConstructionBitGeometry
