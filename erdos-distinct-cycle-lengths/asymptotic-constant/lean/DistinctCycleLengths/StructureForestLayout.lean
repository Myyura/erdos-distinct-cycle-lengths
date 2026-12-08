module
public import DistinctCycleLengths.StructureMarkedForest

/-! Packaging the nonempty forest components, preserving the whole
spokes and separating the independent child networks. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} {D : MarkedRigid G x y}
variable {v : Fin D.F.n} {N : P→Network} {idx : Fin d→P} {K : ℕ}
namespace MarkedForest
variable (M : MarkedForest D v N idx K) (fallback : P)
def Rows := {c : M.F.ConnectedComponent // Nonempty (M.spine fallback c).I}
instance rowsFinite : Fintype (M.Rows fallback) := inferInstanceAs (Fintype {c : M.F.ConnectedComponent // Nonempty (M.spine fallback c).I})
def rowSite (a : (c : M.Rows fallback) × (M.spine fallback c.val).I) : ↥M.light :=
  ⟨a.2.val,a.2.property.1⟩

theorem rowSite_inj : Function.Injective (M.rowSite fallback) := by
  rintro ⟨⟨c,hc⟩,a⟩ ⟨⟨d,hd⟩,b⟩ eq
  have same : a.val=b.val := congrArg Subtype.val eq
  have ac : M.F.connectedComponentMk (apexSite D.F.graph v a.val)=c := a.property.2
  have bd : M.F.connectedComponentMk (apexSite D.F.graph v b.val)=d := b.property.2
  obtain rfl : c=d := ac.symm.trans ((congrArg (fun z => M.F.connectedComponentMk (apexSite D.F.graph v z)) same).trans bd)
  exact congrArg (Sigma.mk _) (Subtype.ext same)

theorem rowSite_surj : Function.Surjective (M.rowSite fallback) := by
  intro i
  let c := M.F.connectedComponentMk (apexSite D.F.graph v i.val)
  let site : (M.spine fallback c).I := ⟨i.val,i.property,rfl⟩
  exact ⟨⟨⟨c,⟨site⟩⟩,site⟩,rfl⟩

theorem child_apart (c d : M.F.ConnectedComponent) (ne : c≠d)
    (a : (M.spine fallback c).A⊕(M.spine fallback c).I) (b : (M.spine fallback d).A⊕(M.spine fallback d).I) :
    (M.embedding fallback c).edge a ≠ (M.embedding fallback d).edge b := by
  intro eq
  have same := (rimIndex D v).injective ((M.embedding_eq fallback c a).symm.trans ((congrArg Fin.succ eq).trans (M.embedding_eq fallback d b)))
  cases a with
  | inl a =>
    cases b with
    | inl b => exact component_edge_apart _ _ M.sub c d ne a b (Sum.inl.inj same)
    | inr b => contradiction
  | inr a =>
    cases b with
    | inl b => contradiction
    | inr b =>
      have ab : a.val=b.val := Sum.inr.inj same
      have ac : M.F.connectedComponentMk (apexSite D.F.graph v a.val)=c := a.property.2
      have bd : M.F.connectedComponentMk (apexSite D.F.graph v b.val)=d := b.property.2
      exact ne (ac.symm.trans ((congrArg (fun z => M.F.connectedComponentMk (apexSite D.F.graph v z)) ab).trans bd))

def chosen (j : Fin d) : Finset (Fin (N (idx j)).edgeCount) :=
  ((card_pos.mp (show 0<(allPaths (N (idx j)).graph (.inl false) (.inl true)).card from
    (show 0<(N (idx j)).rank+1 by omega).trans_le (N (idx j)).rank_lt_paths))).choose

theorem valid (j : Fin d) : PathSet (N (idx j)).graph (.inl false) (.inl true) (chosen (N:=N) (idx:=idx) j) := by
  unfold chosen
  exact (mem_filter.mp (Exists.choose_spec _)).2

def route (c : M.F.ConnectedComponent) (a : (M.spine fallback c).A) := chosen (N:=N) (idx:=idx) ((M.embedding fallback c).edge (.inl a))

def transfer (c : M.F.ConnectedComponent) :=
  (M.spine fallback c).rigidPiece N (M.embedding fallback c) (fun i => N (idx i))
    (fun i => congrArg N (M.owner_eq fallback c i).symm) (M.route fallback c) (fun _ => valid _)

def layout : RigidLayout N idx G K where
  rows := M.Rows fallback
  piece c := M.spine fallback c.val
  filled c := c.property
  transfer c := M.transfer fallback c.val
  detached := M.detached
  separate := by
    intro c d ne a b
    refine disjoint_left.mpr fun z ha hb => ?_
    have l := StationSpine.rigid_source _ _ _ _ _ _ _ _ z ha
    have r := StationSpine.rigid_source _ _ _ _ _ _ _ _ z hb
    exact M.child_apart fallback _ _ (fun eq => ne (Subtype.ext eq)) _ _ (l.symm.trans r)
  avoids := by
    intro c a j hj b hit
    have image := StationSpine.rigid_source _ _ _ _ _ _ _ _ _ hit
    have eq : j=(M.embedding fallback c.val).edge ((M.spine fallback c.val).indexOf N a) := image
    obtain ⟨pos,off⟩ := (mem_filter.mp hj).2
    rcases a with a|⟨i,b⟩
    · change j=(M.embedding fallback c.val).edge (.inl a) at eq
      rw [eq,M.embedding_base] at pos
      omega
    · change j=(M.embedding fallback c.val).edge (.inr i) at eq
      rw [eq,M.embedding_spoke] at off
      exact off (mem_image_of_mem _ (mem_univ _))
  slot := ⟨fun a => M.spoke (M.rowSite fallback a),M.spoke_injective.comp (M.rowSite_inj fallback)⟩
  owner := by rintro ⟨c,i⟩; exact (M.owner_eq fallback c.val i).trans (congrArg idx (M.embedding_spoke fallback c.val i))
  small a := M.spoke_small (M.rowSite fallback a)
  slot_outside := by
    rintro a h
    exact (mem_filter.mp h).2.2 (mem_image_of_mem _ (mem_univ _))

end MarkedForest
end DistinctCycleLengths.Structure
