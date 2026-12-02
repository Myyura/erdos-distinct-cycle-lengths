module
public import DistinctCycleLengths.StationCycleBasis

/-! Every unmarked cycle in a block is the symmetric difference of two
cycles through the mark. The proof uses a shortest path of fundamental
cycles and its prefix. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision MetricTrees
open scoped Classical symmDiff

private theorem proper_prefix {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a z : V}
    (ne : a ≠ z) (p : InducedPath G a z) :
    ∃ w, ∃ q : InducedPath G a w, pathSet p = insert z (pathSet q) ∧ z ∉ pathSet q := by
  have pos : 0<p.length := by
    by_contra! zero
    have eq : (0 : Fin (p.length+1)) = Fin.last _ := Fin.ext (by simp; omega)
    exact ne (p.first.symm.trans ((congrArg p.vertex eq).trans p.last))
  let r := p.length-1
  let f (i : Fin (r+1)) : Fin (p.length+1) := ⟨i.val,by have := i.isLt; dsimp [r] at *; omega⟩
  let q : InducedPath G a (p.vertex (f (Fin.last _))) :=
    ⟨r,fun i => p.vertex (f i),fun i j eq => Fin.ext (congrArg (fun t : Fin (p.length+1) => t.val) (p.injective eq)),
      p.first,rfl,fun i j => p.adj (f i) (f j)⟩
  refine ⟨_,q,?_,?_⟩
  · ext v
    constructor
    · intro mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      by_cases last : i.val=p.length
      · exact mem_insert.mpr (Or.inl ((congrArg p.vertex (Fin.ext last : i = Fin.last _)).trans p.last))
      · let j : Fin (r+1) := ⟨i.val,by have := i.isLt; dsimp [r]; omega⟩
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,mem_univ _,congrArg p.vertex (Fin.ext rfl : f j=i)⟩))
    · intro mem
      rcases mem_insert.mp mem with rfl|mem
      · exact mem_image.mpr ⟨Fin.last _,mem_univ _,p.last⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨f i,mem_univ _,rfl⟩
  · intro mem
    obtain ⟨i,_,hit⟩ := mem_image.mp mem
    have eq : f i = Fin.last _ := p.injective (hit.trans p.last.symm)
    have same := congrArg Fin.val eq
    have lt : i.val<r+1 := i.isLt
    change i.val=p.length at same
    dsimp [r] at lt
    omega

theorem cycle_as_marked_pair {m n : ℕ} (G : Edges m n) (block : isCyclicBlock G=true)
    {c : Finset (Fin m)} (hc : c ∈ cycles G) {e : Fin m} (off : e ∉ c)
    (conn : spans G (univ.erase e)) :
    ∃ s ∈ cycles G, ∃ t ∈ cycles G, e ∈ s ∧ e ∈ t ∧ s ∆ t = c := by
  obtain ⟨b,i,j,mark,ne,fund⟩ := fundamental_avoiding G hc off conn
  obtain ⟨p⟩ := exists_induced_path (overlap_preconnected b block i j)
  obtain ⟨w,q,plus,absent⟩ := proper_prefix ne p
  let s := assemble b (pathSet p)
  let t := assemble b (pathSet q)
  have spec {u} (a : InducedPath (overlapGraph b) i u) :
      assemble b (pathSet a) ∈ cycles G ∧ e ∈ assemble b (pathSet a) := by
    refine ⟨(mem_cycles_iff ..).mpr (minimal_cycle (path_minimal b a)),?_⟩
    have mem : i ∈ pathSet a := mem_image.mpr ⟨0,mem_univ _,a.first⟩
    rw [← coordinates_assemble b (pathSet a)] at mem
    exact mark ▸ (mem_filter.mp mem).2
  refine ⟨s,(spec p).1,t,(spec q).1,(spec p).2,(spec q).2,?_⟩
  have parity : EvenEdges G (s ∆ t) := by
    intro x
    rw [boundary_symmetric_difference,assemble_even b (pathSet p) x,assemble_even b (pathSet q) x,zero_add]
  apply even_determined b parity (cycle_minimal ((mem_cycles_iff ..).mp hc)).2.1
  have point (S : Finset (Fin m)) (a : Chord b) : a ∈ coordinates b S ↔ a.val ∈ S := by simp [coordinates]
  have last : coordinates b c = {j} := by
    ext a
    rw [point,← fund,← show a.val ∈ b.fund j \ b.forest ↔ a.val ∈ b.fund j by simp [a.property],b.chord]
    simp [Subtype.ext_iff]
  rw [last]
  ext a
  rw [point,mem_symmDiff,← point s a,← point t a]
  simp only [s,t,coordinates_assemble,plus,mem_insert,mem_singleton]
  by_cases eq : a=j <;> grind

end DistinctCycleLengths.Stations
