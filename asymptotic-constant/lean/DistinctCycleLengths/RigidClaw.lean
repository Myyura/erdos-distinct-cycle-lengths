module
public import DistinctCycleLengths.RigidFanPaths
public import DistinctCycleLengths.RigidSingleGrowth

/-! The unused vertex of a smooth model attaches to three distinct old
branch vertices by arcs disjoint except at their common new vertex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton}

structure Claw (M : LinkModel F) where
  root : Fin F.n
  newRoot : root∉M.drawing.old
  tip : Fin 3 ↪ M.verts
  arm : ∀ i,Arc F.graph (M.drawing.old∪{root}) M.drawing.used root (M.vertex (.inl (tip i)))
  common : ∀ i j,i≠j → ∀ k l,(arm i).vertex k=(arm j).vertex l → (arm i).vertex k=root

variable (M : LinkModel F)

theorem has_claw (short : ∀ i,M.inner i=0) (missing : ¬Function.Surjective M.vertex) : Nonempty M.Claw := by
  classical
  obtain ⟨x,outside⟩ : ∃ x,x∉M.drawing.old := not_forall.mp missing
  let b (v : M.verts) := M.vertex (.inl v)
  let B := univ.image b
  have eqB (u : Fin F.n) : u∈B ↔ u∈M.drawing.old := by
    constructor
    · rintro h;obtain ⟨v,_,rfl⟩ := mem_image.mp h;exact ⟨.inl v,rfl⟩
    · rintro ⟨z,rfl⟩;obtain ⟨v,rfl⟩ := M.node_is_branch short z;exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  have inj : Function.Injective b := fun _ _ h => Sum.inl.inj (M.vertex.injective h)
  have size : 3≤B.card := by
    rw [card_image_of_injective _ inj,card_univ];exact M.rigid.1.le
  obtain ⟨fan⟩ := exists_fan F.rigid x B (fun h => outside ((eqB x).mp h)) size
  have branch (i) : ∃ v : M.verts,b v=fan.tip i := by
    obtain ⟨v,_,eq⟩ := mem_image.mp (fan.inTarget i);exact ⟨v,eq⟩
  choose t ht using branch
  let tip : Fin 3 ↪ M.verts := ⟨t,by
    intro i j h;by_contra ne
    have same := (ht i).symm.trans ((congrArg b h).trans (ht j))
    have atRoot := fan.meet i j ne (fan.tip i) (fan.arm i).end_mem_support
      (by rw [same];exact (fan.arm j).end_mem_support)
    exact outside ((eqB x).mp (atRoot ▸ fan.inTarget i))⟩
  have arcs (i) : ∃ A : Arc F.graph (M.drawing.old∪{x}) M.drawing.used x (M.vertex (.inl (tip i))),
      ∀ k,A.vertex k∈(fan.arm i).support := by
    have eq : M.vertex (.inl (tip i))=fan.tip i := ht i
    rw [eq]
    apply Arc.of_walk_inside _ (fan.path i)
    · intro z;exact outside ((eqB x).mp (z ▸ fan.inTarget i))
    · intro z hz hOld
      rcases hOld with old|root
      · exact Or.inr (fan.first_hit i z hz ((eqB z).mpr old))
      · exact Or.inl root
    · exact fun e he z hz => Or.inl (M.drawing.endpoints_used e he z hz)
    · intro _ hit;exact outside (M.drawing.endpoints_used _ hit x (Sym2.mem_mk_left ..))
  choose arm inside using arcs
  exact ⟨⟨x,outside,tip,arm,fun i j ne k l eq => fan.meet i j ne _ (inside i k) (eq ▸ inside j l)⟩⟩

end DistinctCycleLengths.RigidApex.LinkModel
