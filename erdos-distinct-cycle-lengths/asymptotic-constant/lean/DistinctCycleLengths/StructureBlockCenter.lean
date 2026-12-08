module
public import DistinctCycleLengths.StructureCentroidView

/-! The whole block admits a centroid network expansion with small or
three-connected underlying simple skeleton. Parallel real edges remain
distinct labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical
variable {E V : Type*} (g : E → V × V)

def trivialExpansion : EndpointIso (expand g (fun _ => unitNetwork.{0,0})) g where
  edge := {
    toFun := Sigma.fst
    invFun := fun i => ⟨i,PUnit.unit⟩
    left_inv := by rintro ⟨i,u⟩; cases u; rfl
    right_inv := fun _ => rfl }
  vertex := {
    toFun := fun | .inl v => v | .inr ⟨_,z⟩ => nomatch z
    invFun := Sum.inl
    left_inv := by rintro (v|⟨_,q⟩); rfl; exact nomatch q
    right_inv := fun _ => rfl }
  incidence _ := rfl

variable {m n : ℕ} (G : Edges m n)

theorem block_connectivity (hg : isCyclicBlock G=true) (big : 3≤m+1-n) :
    (∀ e,(G e).1≠(G e).2) ∧ BiconnectedOn G univ univ := by
  have full := block_connected hg
  simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
  rcases hg with h|⟨nl,t⟩
  · omega
  refine ⟨nl,?_⟩
  intro blocked
  cases blocked with
  | none => simpa [alive] using full
  | some v =>
    rcases t with ⟨rfl,_⟩|⟨_,after⟩
    · have two (x y : Fin 2) (hx : x ≠ v) (hy : y ≠ v) : x=y := by
        fin_cases x <;> fin_cases y <;> fin_cases v <;> simp_all
      have diff : ∃ w : Fin 2,w≠v := by fin_cases v; exact ⟨1,by decide⟩; exact ⟨0,by decide⟩
      obtain ⟨w,hw⟩ := diff
      refine ⟨⟨w,mem_univ _,by simpa [alive] using hw⟩,?_⟩
      intro c _ x hx y hy
      exact congrArg c (two x y (by simpa [alive] using hx.2) (by simpa [alive] using hy.2))
    · simpa [alive] using (cut_iff_vertex G _).mp (after v)

def initialView (hg : isCyclicBlock G=true) (big : 3≤m+1-n) : CentroidView G where
  edges := Fin m
  verts := Fin n
  graph := G
  B := fun _ => PUnit
  W := fun _ => PEmpty
  net := fun _ => unitNetwork
  output := trivialExpansion G
  bico := (block_connectivity G hg big).2
  noloop := (block_connectivity G hg big).1
  netWhole _ := unit_whole
  netBico _ := unit_closed
  netNonloop _ _ := Sum.inl_injective.ne (by decide)
  balanced _ := by simp [labelledRank,External]; omega

theorem block_centroid (hg : isCyclicBlock G=true) (big : 3≤m+1-n) :
    ∃ C : CentroidView G, Fintype.card C.verts ≤ 3 ∨ VertexConnectivity (underlying C.graph) 3 :=
  (initialView G hg big).reduce

end DistinctCycleLengths.Structure
