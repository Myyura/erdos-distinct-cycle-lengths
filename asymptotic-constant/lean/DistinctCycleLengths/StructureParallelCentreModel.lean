module
public import DistinctCycleLengths.StructureParallelComplement

/-! Making a selected parallel class the skeleton, with its whole
complement on one additional edge. The endpoint isomorphism fixes all
original network edges, including their orientation. -/
@[expose] public section
namespace DistinctCycleLengths.Structure.ParallelClass
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {g : I→V×V} (P : ParallelClass g)

abbrev Branch := Option ↥P.labels
def fibers : P.Branch→Type | none => ↥P.others | some _ => PUnit
def priv : P.Branch→Type | none => P.Inner | some _ => PEmpty

instance (j : P.Branch) : Fintype (P.fibers j) := match j with
  | none => inferInstanceAs (Fintype ↥P.others)
  | some _ => inferInstanceAs (Fintype PUnit)
instance (j : P.Branch) : Fintype (P.priv j) := match j with
  | none => inferInstanceAs (Fintype P.Inner)
  | some _ => inferInstanceAs (Fintype PEmpty)

def poles : P.Branch→Bool×Bool
  | none => (false,true)
  | some i => if (g i.val).1=P.a then (false,true) else (true,false)
def base : (j : P.Branch) → P.fibers j → External (P.priv j) × External (P.priv j)
  | none => fun e => onEnds P.encode (g e.val)
  | some _ => unitNetwork

def edgeDecode : Private P.fibers → I
  | ⟨none,e⟩ => e.val
  | ⟨some j,_⟩ => j.val

def edgeEquiv : Private P.fibers ≃ I where
  toFun := P.edgeDecode
  invFun i := if h : i∈P.labels then ⟨some ⟨i,h⟩,PUnit.unit⟩ else ⟨none,⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩⟩
  left_inv := by
    rintro ⟨(_|i),e⟩
    · have ne := (mem_sdiff.mp e.property).2
      simp [edgeDecode,ne]; rfl
    · cases e; simp [edgeDecode,i.property]
  right_inv i := by dsimp only; split <;> rfl

def vertexDecode : Bool ⊕ Private P.priv → V
  | .inl b => P.pole b
  | .inr ⟨none,v⟩ => v.val
  | .inr ⟨some _,v⟩ => nomatch v

def vertexEquiv : (Bool ⊕ Private P.priv) ≃ V where
  toFun := P.vertexDecode
  invFun v := match P.encode v with
    | .inl b => .inl b
    | .inr w => .inr ⟨none,w⟩
  left_inv := by
    rintro (b|⟨(_|i),w⟩)
    · cases b <;> simp [vertexDecode,pole,P.encode_a,P.encode_b]
    · change (match P.encode (P.decode (.inr w)) with | .inl b => _ | .inr w => _) = _
      rw [P.encode_decode]
    · exact nomatch w
  right_inv v := by
    dsimp only
    have h := P.decode_encode v
    cases hv : P.encode v with
    | inl b => rw [hv] at h; exact h
    | inr w => rw [hv] at h; exact h

omit [Fintype I] [Fintype V] in
theorem poles_differ (j : P.Branch) : (P.poles j).1≠(P.poles j).2 := by
  cases j with
  | none => exact Bool.false_ne_true
  | some i => by_cases h : (g i.val).1=P.a <;> simp [poles,h]

omit [Fintype I] [Fintype V] in
private theorem decode_port (z : External P.Inner) : P.vertexEquiv (port P.poles none z)=P.decode z := by
  rcases z with b|w
  · cases b <;> rfl
  · rfl

def asExpansion : EndpointIso (expand P.poles P.base) g where
  edge := P.edgeEquiv
  vertex := P.vertexEquiv
  incidence := by
    rintro ⟨(_|i),e⟩
    · exact Prod.ext ((P.decode_port _).trans (P.decode_encode _)) ((P.decode_port _).trans (P.decode_encode _))
    · change (P.pole (P.poles (some i)).1,P.pole (P.poles (some i)).2)=g i.val
      rcases P.ends i.val i.property with hi|hi <;> simp [poles,hi,pole,P.ne.symm]

def restIso : EndpointIso P.rest (P.base none) := ⟨Equiv.refl _,P.portEquiv,fun _ => rfl⟩

theorem networks_whole (bi : BiconnectedOn g univ univ) (third : ∃ v,v≠P.a∧v≠P.b) (i) : Whole (P.base i) := by
  cases i with
  | none => exact P.restIso.whole (P.rest_whole bi third)
  | some _ => exact unit_whole

theorem networks_closed (bi : BiconnectedOn g univ univ) (i) :
    BiconnectedOn (markedClosure (P.base i) (.inl false) (.inl true)) univ univ := by
  cases i with
  | none =>
    have h := (P.restIso.mark P.a P.b).bi (P.rest_closed bi)
    change BiconnectedOn (markedClosure (P.base none) (P.encode P.a) (P.encode P.b)) _ _ at h
    rwa [P.encode_a,P.encode_b] at h
  | some _ => exact unit_closed

omit [Fintype V] in
theorem networks_loopless (nl : ∀i,(g i).1≠(g i).2) (j) (e : P.fibers j) : (P.base j e).1 ≠ (P.base j e).2 := by
  cases j with
  | none => exact P.portEquiv.injective.ne (nl _)
  | some _ => exact Sum.inl_injective.ne (by decide : false≠true)

end
end DistinctCycleLengths.Structure.ParallelClass
