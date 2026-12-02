module
public import DistinctCycleLengths.RigidBGModel
public import DistinctCycleLengths.RigidSplitIncidence

/-! Indexing an open ear of a subdivision by its actual consecutive
vertices and edges; none of the new private vertices or edges were used
by the old embedding. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision TwoTrees Structure
open scoped Classical
variable {X V I : Type*} {H : SimpleGraph X}

structure Arc (H : SimpleGraph X) (old : Set X) (used : Set (Sym2 X)) (a b : X) where
  inner : ℕ
  vertex : Fin (inner+1+1) ↪ X
  first : vertex 0=a
  last : vertex (Fin.last (inner+1))=b
  steps : ∀ j : Fin (inner+1),H.Adj (vertex j.castSucc) (vertex j.succ)
  privateNode : ∀ j : Fin inner,vertex j.succ.castSucc ∉ old
  newEdge : ∀ j : Fin (inner+1),s(vertex j.castSucc,vertex j.succ) ∉ used

namespace Arc
variable {old : Set X} {used : Set (Sym2 X)} {a b : X}

theorem of_walk_inside (w : H.Walk a b) (path : w.IsPath) (ne : a≠b)
    (outer : ∀ x∈w.support,x∈old → x=a ∨ x=b)
    (closed : ∀ e∈used,∀ x∈e,x∈old) (short : w.length=1 → s(a,b)∉used) :
    ∃ A : Arc H old used a b,∀ k,A.vertex k∈w.support := by
  have npos : w.length≠0 := by
    intro z;apply ne
    exact w.getVert_zero.symm.trans (z ▸ w.getVert_length)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero npos
  let p : Fin (d+1+1) ↪ X := ⟨fun j => w.getVert j.val,fun j l h => Fin.ext
    (path.getVert_injOn (by change j.val≤w.length;omega) (by change l.val≤w.length;omega) h)⟩
  have start : p 0 = a := w.getVert_zero
  have finish : p (Fin.last (d+1))=b := by change w.getVert (Nat.succ d)=b;rw [←hd];exact w.getVert_length
  have decideEnd (i : Fin (d+1+1)) (hit : p i∈old) : i=0 ∨ i=Fin.last (d+1) := by
    rcases outer _ (w.getVert_mem_support _) hit with f|f
    · exact Or.inl (p.injective (f.trans start.symm))
    · exact Or.inr (p.injective (f.trans finish.symm))
  refine ⟨⟨d,p,start,finish,fun j => w.adj_getVert_succ (by change j.val<w.length;omega),?_,?_⟩,fun k => w.getVert_mem_support k.val⟩
  · intro j old
    rcases decideEnd j.succ.castSucc old with f|f
    · have n := congrArg Fin.val f
      change j.val+1=0 at n;omega
    · have n := congrArg Fin.val f
      change j.val+1=d+1 at n;omega
  · intro j usedStep
    have left := decideEnd j.castSucc (closed _ usedStep _ (Sym2.mem_mk_left ..))
    have right := decideEnd j.succ (closed _ usedStep _ (Sym2.mem_mk_right ..))
    have z : j.castSucc = 0 := left.resolve_right (Fin.castSucc_ne_last j)
    have l : j.succ=Fin.last (d+1) := right.resolve_left (Fin.succ_ne_zero j)
    have n := congrArg Fin.val z
    have m := congrArg Fin.val l
    change j.val=0 at n
    change j.val+1=d+1 at m
    rw [z,l,start,finish] at usedStep
    exact short (by omega) usedStep

theorem of_walk (w : H.Walk a b) (path : w.IsPath) (ne : a≠b)
    (outer : ∀ x∈w.support,x∈old → x=a ∨ x=b)
    (closed : ∀ e∈used,∀ x∈e,x∈old) (short : w.length=1 → s(a,b)∉used) :
    Nonempty (Arc H old used a b) :=
  ⟨(of_walk_inside w path ne outer closed short).choose⟩

variable (A : Arc H old used a b)

def edge : Fin (A.inner+1) ↪ H.edgeSet where
  toFun j := ⟨s(A.vertex j.castSucc,A.vertex j.succ),A.steps j⟩
  inj' := by
    intro i j h
    have eq := congrArg (fun e : H.edgeSet => e.val) h
    rcases Sym2.eq_iff.mp eq with ⟨l,_⟩|⟨l,r⟩
    · exact Fin.ext (congrArg (fun z : Fin (A.inner+1+1) => z.val) (A.vertex.injective l))
    · have v := congrArg Fin.val (A.vertex.injective l)
      have w := congrArg Fin.val (A.vertex.injective r)
      simp at v w;omega

end Arc

structure Drawing (H : SimpleGraph X) (g : I → V × V) (d : I → ℕ) where
  vertex : Node V d ↪ X
  edge : Seg d ↪ H.edgeSet
  incidence : ∀ t,let p := segments g d t
    s(vertex p.1,vertex p.2)=(edge t).val

namespace Drawing
variable {g : I → V × V} {d : I → ℕ} (D : Drawing H g d)

def used := Set.range (fun s => (D.edge s).val)
def old := Set.range D.vertex

theorem endpoints_used (t) (ht : t∈D.used) : ∀ x∈t,x∈D.old := by
  obtain ⟨s,rfl⟩ := ht
  change ∀ x∈(D.edge s).val,x∈D.old
  rw [←D.incidence]
  intro x hx
  rcases Sym2.mem_iff.mp hx with h|h <;> exact ⟨_,h.symm⟩

def promote (P : Pins d) : Drawing H (P.splitGraph g) P.size where
  vertex := (P.splitIso g).vertex.toEmbedding.trans D.vertex
  edge := (P.splitIso g).edge.toEmbedding.trans D.edge
  incidence z := by
    have e := congrArg (onEnds D.vertex) (P.split_incidence g z)
    exact (congrArg (fun p : X × X => s(p.1,p.2)) e).trans (D.incidence _)

theorem promote_ranges (P : Pins d) : (D.promote P).old=D.old ∧ (D.promote P).used=D.used := by
  constructor
  · ext x
    constructor
    · rintro ⟨z,rfl⟩;exact ⟨(P.splitIso g).vertex z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := (P.splitIso g).vertex.surjective z
      exact ⟨t,rfl⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩;exact ⟨(P.splitIso g).edge z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := (P.splitIso g).edge.surjective z
      exact ⟨t,rfl⟩

end Drawing

def LinkModel.drawing {F : Skeleton} (M : LinkModel F) : Drawing F.graph M.graph M.inner :=
  ⟨M.vertex,M.edge,M.incidence⟩

end DistinctCycleLengths.RigidApex
