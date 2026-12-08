module
public import DistinctCycleLengths.RigidClaw

/-! The cross-free three-fan is an actual labelled extension of the old
subdivision, with disjoint edge images and private internal vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Claw
open SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (C : M.Claw)

def graph : M.links ⊕ Fin 3 → Option M.verts × Option M.verts
  | .inl i => (some (M.graph i).1,some (M.graph i).2)
  | .inr j => (none,some (C.tip j))
def size : M.links ⊕ Fin 3 → ℕ := Sum.elim M.inner (fun i => (C.arm i).inner)

def nodeView : Mesh.Subdivision.Node (Option M.verts) C.size ≃ M.Node ⊕ Option ((i : Fin 3) × Fin (C.arm i).inner) where
  toFun
    | .inl none => .inr none
    | .inl (some v) => .inl (.inl v)
    | .inr ⟨.inl i,k⟩ => .inl (.inr ⟨i,k⟩)
    | .inr ⟨.inr i,k⟩ => .inr (some ⟨i,k⟩)
  invFun
    | .inr none => .inl none
    | .inl (.inl v) => .inl (some v)
    | .inl (.inr ⟨i,k⟩) => .inr ⟨.inl i,k⟩
    | .inr (some ⟨i,k⟩) => .inr ⟨.inr i,k⟩
  left_inv := by rintro ((_ | v) | ⟨(i|i),k⟩) <;> rfl
  right_inv := by rintro ((v|⟨i,k⟩)|(_|⟨i,k⟩)) <;> rfl

def mid (i : Fin 3) (k : Fin (C.arm i).inner) := (C.arm i).vertex k.succ.castSucc

theorem mid_private (i : Fin 3) (k : Fin (C.arm i).inner) :
    C.mid i k∉M.drawing.old ∧ C.mid i k≠C.root := by
  have h := (C.arm i).privateNode k
  exact ⟨fun a => h (Or.inl a),fun a => h (Or.inr a)⟩

def added : Option ((i : Fin 3) × Fin (C.arm i).inner) ↪ Fin F.n where
  toFun | none => C.root | some ⟨i,k⟩ => C.mid i k
  inj' := by
    rintro (_|⟨i,k⟩) (_|⟨j,l⟩) h
    · rfl
    · exact ((C.mid_private j l).2 h.symm).elim
    · exact ((C.mid_private i k).2 h).elim
    · by_cases same : i=j
      · subst j
        have eq := congrArg Fin.val ((C.arm i).vertex.injective h)
        have kl : k=l := Fin.ext (by change k.val+1=l.val+1 at eq;omega)
        rw [kl]
      · exact ((C.mid_private i k).2 (C.common i j same k.succ.castSucc l.succ.castSucc h)).elim

theorem added_new (z) : C.added z∉M.drawing.old := by
  rcases z with _|⟨i,k⟩
  · exact C.newRoot
  · exact (C.mid_private i k).1

def vertex : Mesh.Subdivision.Node (Option M.verts) C.size ↪ Fin F.n :=
  C.nodeView.toEmbedding.trans ⟨Sum.elim M.vertex C.added,by
    rintro (a|b) (c|d) eq
    · exact congrArg Sum.inl (M.vertex.injective eq)
    · exact (C.added_new d ⟨a,eq⟩).elim
    · exact (C.added_new b ⟨c,eq.symm⟩).elim
    · exact congrArg Sum.inr (C.added.injective eq)⟩

def edge : Seg C.size ↪ F.Edge where
  toFun | ⟨.inl i,k⟩ => M.edge ⟨i,k⟩ | ⟨.inr j,k⟩ => (C.arm j).edge k
  inj' := by
    rintro ⟨(i|i),k⟩ ⟨(j|j),l⟩ eq
    · have h := M.edge.injective eq
      exact congrArg (fun z : Seg M.inner => (⟨Sum.inl z.1,z.2⟩ : Seg C.size)) h
    · exact ((C.arm j).newEdge l ⟨⟨i,k⟩,congrArg Subtype.val eq⟩).elim
    · exact ((C.arm i).newEdge k ⟨⟨j,l⟩,congrArg Subtype.val eq.symm⟩).elim
    · by_cases same : i=j
      · subst j
        exact congrArg (fun a => (⟨Sum.inr i,a⟩ : Seg C.size)) ((C.arm i).edge.injective eq)
      · obtain ⟨a,b⟩|⟨a,b⟩ := Sym2.eq_iff.mp (congrArg (fun t : F.Edge => t.val) eq)
        all_goals
          have left := C.common i j same _ _ a
          have right := C.common i j same _ _ b
          exact ((C.arm i).steps k).ne (left.trans right.symm) |>.elim

def drawing : Drawing F.graph C.graph C.size where
  vertex := C.vertex
  edge := C.edge
  incidence := by
    rintro ⟨(i|i),k⟩
    · have left : C.vertex (segments C.graph C.size ⟨.inl i,k⟩).1=M.vertex (segments M.graph M.inner ⟨i,k⟩).1 := by
        cases k using Fin.cases <;> rfl
      have right : C.vertex (segments C.graph C.size ⟨.inl i,k⟩).2=M.vertex (segments M.graph M.inner ⟨i,k⟩).2 := by
        change Fin (M.inner i+1) at k
        change C.vertex (Fin.lastCases (n := M.inner i) (.inl (some (M.graph i).2))
          (fun a => (Sum.inr ⟨Sum.inl i,a⟩ : Mesh.Subdivision.Node (Option M.verts) C.size)) k)=
          M.vertex (Fin.lastCases (n := M.inner i) (.inl (M.graph i).2) (fun a => (Sum.inr ⟨i,a⟩ : M.Node)) k)
        cases k using Fin.lastCases <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
      exact (congrArg₂ Sym2.mk left right).trans (M.incidence _)
    · have left : C.vertex (segments C.graph C.size ⟨.inr i,k⟩).1=(C.arm i).vertex k.castSucc := by
        cases k using Fin.cases with
        | zero => exact (C.arm i).first.symm
        | succ j => rfl
      have right : C.vertex (segments C.graph C.size ⟨.inr i,k⟩).2=(C.arm i).vertex k.succ := by
        cases k using Fin.lastCases with
        | last => simp only [segments,Fin.lastCases_last];exact (C.arm i).last.symm
        | cast j => simp only [segments,Fin.lastCases_castSucc];rfl
      exact congrArg₂ Sym2.mk left right

end DistinctCycleLengths.RigidApex.LinkModel.Claw
