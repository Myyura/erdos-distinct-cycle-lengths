module
public import DistinctCycleLengths.RigidThreeEdgeBarrier

/-! The two one-vertex barriers are exactly the two ends of the third
edge. Any different separating pair would disconnect the ambient
three-connected graph after deleting at most two vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
variable {e f : Sym2 X} (R : Rails G e f) {x y : X}

def Sided (R : Rails G e f) (x y : X) : Prop :=
  (∀ v∈support R.top, ∀ p : G.Path y v, Disjoint (support p) (support R.bottom) → x∈support p) ∧
  (∀ v∈support R.bottom, ∀ p : G.Path x v, Disjoint (support p) (support R.top) → y∈support p)

theorem sides (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (long : R.a≠R.c) (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y)) :
    Sided R x y ∨ Sided R y x := by
  classical
  have ds := Set.disjoint_left.mp R.disjoint
  obtain ⟨L,ls,left⟩ := rail_barrier R edge (fun h => xo (.inr h)) (fun h => yo (.inr h)) ef bad
  obtain ⟨D,rs,right⟩ := rail_barrier R.flipSide edge (fun h => xo (.inl h)) (fun h => yo (.inl h)) ef bad
  let Q := L∪D
  have size : Q.card<3 := by have := card_union_le L D; dsimp [Q]; omega
  let A : Set X := {x,y}
  let B := support R.top ∪ support R.bottom
  have Bpos : (B \ (Q:Set X)).Nonempty := by
    have A₀ : R.a∈support R.top := R.top.val.start_mem_support
    have A₁ : R.c∈support R.top := R.top.val.end_mem_support
    have B₀ : R.b∈support R.bottom := R.bottom.val.start_mem_support
    have ab : R.a≠R.b := fun eq => ds A₀ (eq.symm ▸ B₀)
    have cb : R.c≠R.b := fun eq => ds A₁ (eq.symm ▸ B₀)
    have card : ({R.a,R.c,R.b}:Finset X).card=3 := by simp [long,ab,cb]
    obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card (t:={R.a,R.c,R.b}) (card ▸ size)
    refine ⟨v,?_,out⟩
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact Or.inl A₀
    · exact Or.inl A₁
    · exact Or.inr B₀
  have includeEnds (z : X) (hz : z∈A) : z∈Q := by
    by_contra missed
    obtain ⟨a,ha,b,hb,p,hp,away,meet⟩ := ear_avoiding G conn Q size A B ⟨z,hz,missed⟩ Bpos
    have avoids {S : Finset X} (hS : S⊆Q) (cut : ∃ q∈S,q∈support (⟨p,hp⟩ : G.Path a b)) : False := by
      obtain ⟨q,hq,hit⟩ := cut
      exact away q hit (hS hq)
    rcases hb with top|bottom
    · apply avoids (S:=L) (subset_union_left ..)
      apply left a ha b top
      exact Set.disjoint_left.mpr (fun v hv h => ds top ((meet v hv).2 (Or.inr h) ▸ h))
    · apply avoids (S:=D) (subset_union_right ..)
      apply right a ha b bottom
      exact Set.disjoint_left.mpr (fun v hv h => ds ((meet v hv).2 (Or.inl h) ▸ h) bottom)
  have hxy : x≠y := edge.ne
  have xx : x∈L ∨ x∈D := mem_union.mp (includeEnds x (by simp [A]))
  have yy : y∈L ∨ y∈D := mem_union.mp (includeEnds y (by simp [A]))
  have onlyLeft : ∀ a∈L,∀ b∈L,a=b := card_le_one.mp ls
  have onlyRight : ∀ a∈D,∀ b∈D,a=b := card_le_one.mp rs
  have Lstop {a b : X} (ha : a∈L) (hb : b∈A) (v : X) (hv : v∈support R.top) (p : G.Path b v)
      (off : Disjoint (support p) (support R.bottom)) : a∈support p := by
    obtain ⟨z,hz,hit⟩ := left _ hb _ hv p off
    exact onlyLeft z hz a ha ▸ hit
  have Dstop {a b : X} (ha : a∈D) (hb : b∈A) (v : X) (hv : v∈support R.bottom) (p : G.Path b v)
      (off : Disjoint (support p) (support R.top)) : a∈support p := by
    obtain ⟨z,hz,hit⟩ := right _ hb _ hv p off
    exact onlyRight z hz a ha ▸ hit
  rcases xx with xl|xd <;> rcases yy with yl|yd
  · exact (hxy (onlyLeft x xl y yl)).elim
  · exact Or.inl ⟨Lstop xl (by simp [A]),Dstop yd (by simp [A])⟩
  · exact Or.inr ⟨Lstop yl (by simp [A]),Dstop xd (by simp [A])⟩
  · exact (hxy (onlyRight x xd y yd)).elim

end DistinctCycleLengths.RigidApex.ThreeEdges
