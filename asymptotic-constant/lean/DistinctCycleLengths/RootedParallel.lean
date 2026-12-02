module
public import DistinctCycleLengths.RootedVirtual
public import DistinctCycleLengths.StructureParallelReroot

/-! Opening a marked parallel class after parsing its complement.
The remaining real class members can have either orientation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] {g : I→V×V}

theorem parallel_rule (nl : ∀i,(g i).1≠(g i).2) (bi : BiconnectedOn g univ univ)
    (small : Fintype.card V≤2) : HoleRule g := by
  apply hole_rule_of_shapes nl bi
  intro i
  have card := card_le_univ ({(g i).1,(g i).2}:Finset V)
  simp only [card_pair (nl i)] at card
  have all : ({(g i).1,(g i).2}:Finset V)=univ := eq_univ_of_card _ (by simp [nl i]; omega)
  have either (x : V) : x=(g i).1 ∨ x=(g i).2 := by
    simpa only [mem_insert,mem_singleton] using (show x∈({(g i).1,(g i).2}:Finset V) from all ▸ mem_univ x)
  apply Nonempty.intro (Presented.parallel _)
  intro e
  rcases either (g e.val).1 with h|h <;> rcases either (g e.val).2 with j|j
  · exact (nl _ (h.trans j.symm)).elim
  · exact Or.inl (Prod.ext h j)
  · exact Or.inr (Prod.ext h j)
  · exact (nl _ (h.trans j.symm)).elim

variable (P : ParallelClass g)
variable {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (M : (i : I)→B i→External (W i)×External (W i))

def ParallelRest := Parsed (expand P.rest (fun i => M i.val)) (.inl P.a) (.inl P.b)

theorem parallel_splice {t : I} (ht : t∈P.labels) (rest : Nonempty (ParallelRest P M))
    (he : IsEmpty (B t)) (hw : IsEmpty (W t))
    (child : ∀i,i≠t → Nonempty (Parsed (M i) (.inl false) (.inl true))) :
    Nonempty (Parsed (expand g M) (.inl (g t).1) (.inl (g t).2)) := by
  let t' : ↥P.labels := ⟨t,ht⟩
  let slot := some t'
  let m := fun (i : P.Branch) (a : P.fibers i) => M (P.asExpansion.edge ⟨i,a⟩)
  have fold (j : P.Branch) (hj : j≠slot) : Nonempty (Parsed (P.folded M j) (.inl false) (.inl true)) := by
    cases j with
    | none =>
      let A := P.restIso.expand (m none)
      let C := composedIso P.base (fun z => M (P.asExpansion.edge z)) none
      have pin (x : V) : (A.trans C).vertex (.inl x)=
          innerVertex (W:=P.priv) (U:=fun z => W (P.asExpansion.edge z)) none (.inl (P.encode x)) := rfl
      exact ⟨rest.some.transport (A.trans C)
        ((pin _).trans (by rw [P.encode_a]; rfl)) ((pin _).trans (by rw [P.encode_b]; rfl))⟩
    | some i =>
      have real := (child i.val (fun eq => hj (congrArg some (Subtype.ext eq)))).some
      let T (a : P.fibers (some i)) : Parsed (m (some i) a) (.inl false) (.inl true) := real
      let R := unitShape.parse T (by simp) unit_whole (by intro; simp [unitNetwork]) unit_closed
      exact ⟨R.transport (composedIso P.base (fun z => M (P.asExpansion.edge z)) (some i)) rfl rfl⟩
  have ed : IsEmpty (deepEdges (fun z => B (P.asExpansion.edge z)) slot) := ⟨fun ⟨_,a⟩ => he.false a⟩
  have wt : IsEmpty (deepPrivate P.priv (fun z => W (P.asExpansion.edge z)) slot) := ⟨by
    rintro (z|⟨_,a⟩); exact nomatch z; exact hw.false a⟩
  have same : ∀i,SameEnds (P.poles i) (P.poles slot) := by
    intro i
    have ha := P.poles_differ i
    have hb := P.poles_differ slot
    generalize P.poles i=p at *
    generalize P.poles slot=q at *
    obtain ⟨a,b⟩ := p
    obtain ⟨x,y⟩ := q
    cases a <;> cases b <;> cases x <;> cases y <;> simp_all [SameEnds]
  have connected : VertexConnected P.poles (fun _ => True) (·≠slot) := by
    refine ⟨⟨false,trivial⟩,?_⟩
    intro c ok x _ y _
    have h := ok none (by simp [slot]) trivial trivial
    cases x <;> cases y <;> first | rfl | exact h | exact h.symm
  have closed : BiconnectedOn (markedClosure (without P.poles slot) (P.poles slot).1 (P.poles slot).2) univ univ := by
    intro z
    cases z with
    | none =>
      have c := without_whole slot connected
      simp only [alive,ne_eq,reduceCtorEq,not_false_eq_true,mem_univ,and_self]
      exact ⟨c.1,fun f ok => c.2 f (fun i => ok (some i))⟩
    | some b =>
      refine ⟨⟨!b,mem_univ _,by cases b <;> simp [alive]⟩,?_⟩
      intro c _ x hx y hy
      cases x <;> cases y <;> cases b <;> simp_all [alive]
  let core := Presented.parallel (g:=without P.poles slot) (fun i => same i.val)
  let R := core.parse (fun i => (fold i.val i.property).some) (P.poles_differ slot)
    (without_whole slot connected) (fun i => P.poles_differ i.val) closed
  let Q := (emptySlotIso slot (P.folded M) ed wt).trans (P.foldedIso M)
  have both := P.asExpansion.incidence (⟨slot,PUnit.unit⟩ : Private P.fibers)
  exact ⟨R.transport Q (congrArg Sum.inl (congrArg Prod.fst both)) (congrArg Sum.inl (congrArg Prod.snd both))⟩

end DistinctCycleLengths.NetworkBudget
end
