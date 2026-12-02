module
public import DistinctCycleLengths.RigidWeakPairs

/-! At a branch vertex, the first surviving segment of each incident link
embeds the core incidence set in the ambient incidence set. This permits a
fixed ambient degree allowance throughout the expansion. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

theorem degree_in_host (simple : M.Simple) (v : Fin M.normalCore.n) :
    M.normalCore.graph.degree v ≤ F.graph.degree (M.vertex (.inl (M.denormal v))) := by
  let A := M.normalCore.graph.incidenceFinset v
  let B := F.graph.incidenceFinset (M.vertex (.inl (M.denormal v)))
  let tag := M.labelEquiv simple
  let key (x : ↥A) : M.normalCore.Edge := ⟨x.val,(SimpleGraph.mem_incidenceFinset.mp x.property).1⟩
  let link (x : ↥A) := tag.symm (key x)
  have touched (x : ↥A) : M.denormal v∈M.label (link x) := by
    let l := Fintype.equivFin M.verts
    have restore : M.normalTag (link x)=key x := tag.apply_symm_apply _
    have inc : v∈(M.normalTag (link x)).val := restore ▸ (SimpleGraph.mem_incidenceFinset.mp x.property).2
    change v∈s(l (M.graph (link x)).1,l (M.graph (link x)).2) at inc
    rcases Sym2.mem_iff.mp inc with h|h
    · exact Sym2.mem_iff.mpr (Or.inl (l.symm_apply_eq.mpr h))
    · exact Sym2.mem_iff.mpr (Or.inr (l.symm_apply_eq.mpr h))
  let seg (x : ↥A) : Seg M.inner := ⟨link x,if (M.graph (link x)).1=M.denormal v then 0 else Fin.last _⟩
  have inside (x : ↥A) : (M.edge (seg x)).val∈B := by
    apply SimpleGraph.mem_incidenceFinset.mpr
    refine ⟨(M.edge _).property,?_⟩
    rw [←M.incidence]
    by_cases left : (M.graph (link x)).1=M.denormal v
    · apply Sym2.mem_iff.mpr (Or.inl ?_)
      simp only [seg,left,ite_true,segments,Fin.cases_zero]
    · have right := (Sym2.mem_iff.mp (touched x)).resolve_left (Ne.symm left)
      apply Sym2.mem_iff.mpr (Or.inr ?_)
      simp only [seg,left,ite_false,segments,Fin.lastCases_last]
      exact congrArg M.vertex (congrArg Sum.inl right)
  let map (x : ↥A) : ↥B := ⟨_,inside x⟩
  have inj : Function.Injective map := by
    intro x y eq
    have s : M.edge (seg x)=M.edge (seg y) := Subtype.ext (congrArg (fun z : ↥B => z.val) eq)
    have ls : link x=link y := congrArg Sigma.fst (M.edge.injective s)
    exact Subtype.ext (congrArg (fun e : M.normalCore.Edge => e.val) (tag.symm.injective ls))
  simpa only [A,B,Fintype.card_coe,SimpleGraph.card_incidenceFinset_eq_degree] using Fintype.card_le_of_injective map inj

theorem coreDegree_le (simple : M.Simple) : M.coreDegree ≤ maxDegree F.graph := by
  obtain ⟨_,_,v,eq⟩ := max_degree_data M.normalCore.graph M.normalCore.rigid
  change maxDegree M.normalCore.graph≤maxDegree F.graph
  rw [←eq]
  exact (M.degree_in_host simple v).trans (le_sup (f := fun w => F.graph.degree w) (mem_univ _))

def AmbientProperty (e f : F.Edge) : Prop := M.excess+2≤((M.drawnPairs e f).card:ℤ)+maxDegree F.graph

theorem ambient_of_weak (simple : M.Simple) {e f : F.Edge} (weak : M.WeakProperty e f) : M.AmbientProperty e f := by
  have deg := M.coreDegree_le simple
  change M.excess-M.coreDegree+2≤_ at weak
  unfold AmbientProperty;omega

theorem weak_host_pair {e f : F.Edge} (full : Function.Surjective M.edge) (bound : M.AmbientProperty e f) :
    apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card := by
  have h := card_le_card (filter_subset (fun c => ∀ z∈c,z∈Set.range M.edge) (cyclePairs (ends F.graph) e f))
  change (M.drawnPairs e f).card ≤ _ at h
  change M.excess + 2 ≤ ((M.drawnPairs e f).card:ℤ)+maxDegree F.graph at bound
  rw [M.excess_full full] at bound
  have rankEq := rank_eq_cast F.graph F.rigid
  change (F.graph.edgeFinset.card:ℤ)-Fintype.card (Fin F.n)+1=(sizeRank F.graph:ℤ) at rankEq
  rw [Fintype.card_fin] at rankEq
  unfold apexNumber;omega

end DistinctCycleLengths.RigidApex.LinkModel
