module
public import DistinctCycleLengths.RigidCoreLabels
public import DistinctCycleLengths.RigidWalkCircuit

/-! The two Hamilton cycles through opposite edges of the marked K₄ seed. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def square {a b x y : Fin n} (ab : G.Adj a b) (bx : G.Adj b x) (xy : G.Adj x y)
    (ya : G.Adj y a) : G.Walk a a := .cons ab (.cons bx (.cons xy (.cons ya .nil)))

theorem square_cycle {a b x y : Fin n} (ab : G.Adj a b) (bx : G.Adj b x) (xy : G.Adj x y)
    (ya : G.Adj y a) (ax : a≠x) (by' : b≠y) : (square ab bx xy ya).IsCycle := by
  apply (Walk.cons_isCycle_iff ..).mpr
  constructor
  · rw [Walk.isPath_def]
    simp [ab.ne.symm,bx.ne,by',xy.ne,ax.symm,ya.ne]
  · simp [ab.ne,ab.ne.symm,bx.ne,by',ax,ya.ne.symm]

theorem two_in_complete (complete : ∀ x y,x≠y → G.Adj x y) (e f : G.edgeSet) (apart : disjointEdges G e f) :
    2 ≤ (cyclePairs (ends G) e f).card := by
  let a := e.val.out.1;let b := e.val.out.2
  let x := f.val.out.1;let y := f.val.out.2
  have ef : s(a,b)=e.val := e.val.out_eq
  have ff : s(x,y)=f.val := f.val.out_eq
  have ab := G.mem_edgeSet.mp (ef.symm ▸ e.property)
  have xy := G.mem_edgeSet.mp (ff.symm ▸ f.property)
  have ax : a≠x := fun eq => apart a (ef ▸ Sym2.mem_mk_left ..) (eq ▸ ff ▸ Sym2.mem_mk_left ..)
  have ay : a≠y := fun eq => apart a (ef ▸ Sym2.mem_mk_left ..) (eq ▸ ff ▸ Sym2.mem_mk_right ..)
  have bx : b≠x := fun eq => apart b (ef ▸ Sym2.mem_mk_right ..) (eq ▸ ff ▸ Sym2.mem_mk_left ..)
  have by' : b≠y := fun eq => apart b (ef ▸ Sym2.mem_mk_right ..) (eq ▸ ff ▸ Sym2.mem_mk_right ..)
  let p := square ab (complete _ _ bx) xy (complete _ _ (Ne.symm ay))
  let q := square ab (complete _ _ by') xy.symm (complete _ _ (Ne.symm ax))
  let A := cyclePairs (ends G) e f
  have hs : walkEdges p∈A := by
    simp only [A,cyclePairs,mem_filter,mem_univ,true_and,mem_walkEdges]
    exact ⟨cycle_of_walk p (square_cycle _ _ _ _ ax by'),ef ▸ List.mem_cons_self,
      ff ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have ht : walkEdges q∈A := by
    simp only [A,cyclePairs,mem_filter,mem_univ,true_and,mem_walkEdges]
    exact ⟨cycle_of_walk q (square_cycle _ _ _ _ ay bx),ef ▸ List.mem_cons_self,
      ((show s(y,x)=s(x,y) from Sym2.eq_swap).trans ff) ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have ne : walkEdges p≠walkEdges q := by
    let t : G.edgeSet := ⟨s(b,x),complete _ _ bx⟩
    have hp : t∈walkEdges p := (mem_walkEdges ..).mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    intro eq
    have h := (mem_walkEdges ..).mp (eq ▸ hp : t∈walkEdges q)
    change s(b,x)∈[s(a,b),s(b,y),s(y,x),s(x,a)] at h
    simp [ab.ne.symm,bx,by',xy.ne,ax.symm] at h
  exact one_lt_card.mpr ⟨_,hs,_,ht,ne⟩

namespace LinkModel
variable {F : Skeleton} (M : LinkModel F)

def PairProperty (e f : F.Edge) : Prop := ∀ p q : Seg M.inner,M.edge p=e → M.edge q=f →
  M.Separate p.1 q.1 → M.excess≤((M.drawnPairs e f).card:ℤ)

theorem base_pair_property (hs : M.Simple) (complete : ∀ x y,x≠y → (underlying M.graph).Adj x y)
    (small : M.excess≤2) (e f : F.Edge) : M.PairProperty e f := by
  rintro p q rfl rfl apart
  have a := two_in_complete (M.normal_complete complete) _ _ (M.normal_separate apart)
  have b := M.core_pair_bound hs p.1 q.1
  have c := M.draw_count p q
  omega

end LinkModel

namespace MarkedTripod.Cross
variable {F : Skeleton} {mark : F.Edge} {T : MarkedTripod F mark} (C : T.Cross)

theorem six : Fintype.card C.model.links=6 := by
  change Fintype.card (Option (SeedArm ⊕ C.pins.Pos))=6
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_congr C.label,Fintype.card_bool]
  decide

theorem simple : C.model.Simple := by
  let M := C.model
  have top : M.normalCore.graph=⊤ := by
    apply le_antisymm le_top
    intro x y ne;exact M.normal_complete C.complete x y ne
  have cnt : Fintype.card M.normalCore.Edge=6 := by
    change Fintype.card M.normalCore.graph.edgeSet=6
    rw [←Nat.card_eq_fintype_card,top,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    change (Fintype.card (Bool ⊕ C.pins.Pos)).choose 2=6
    rw [C.order];decide
  exact M.simple_of_tag_injective ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨M.normalTag_surjective,C.six.trans cnt.symm⟩).1

theorem property (e f : F.Edge) : C.model.PairProperty e f := by
  apply C.model.base_pair_property C.simple C.complete _ e f
  dsimp only [LinkModel.excess]
  rw [C.six,show Fintype.card C.model.verts=4 from C.order];decide

end MarkedTripod.Cross
end DistinctCycleLengths.RigidApex
