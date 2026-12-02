module
public import DistinctCycleLengths.StationCycleBasis
public import DistinctCycleLengths.MeshChordGraph

/-! Every edge of a cyclic block can be erased without disconnecting its vertices. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
variable {m n : ℕ} (G : Edges m n)

theorem block_erase_spans (hg : isCyclicBlock G=true) (e : Fin m) : spans G (univ.erase e) := by
  classical
  have conn := block_connected hg
  refine ⟨conn.1,?_⟩
  intro c hc u _ w _
  simp only [isCyclicBlock,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hg
  rcases hg with ⟨_,rfl⟩|⟨nl,⟨rfl,two⟩|⟨⟨three,_⟩,del⟩⟩
  · exact congrArg c (Subsingleton.elim _ _)
  · have : 0<(univ.erase e).card := by simp; omega
    obtain ⟨j,hj⟩ := card_pos.mp this
    have col := hc j hj trivial trivial
    have diff := nl j
    generalize (G j).1=a, (G j).2=b at col diff
    fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases w <;> simp_all
  · let a := (G e).1
    let b := (G e).2
    have few : ({a,b} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      have bound := card_insert_le a ({b}:Finset (Fin n))
      simp only [card_singleton,card_univ,Fintype.card_fin] at *
      omega
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card few
    have off : z≠a ∧ z≠b := by simpa using hz
    have avoid (t : Fin n) (edge : t=a ∨ t=b) (v : Fin n) (vt : v≠t) (zt : z≠t) : c v=c z := by
      apply ((cut_iff_vertex G _).mp (del t)).2 c _ v (by simpa) z (by simpa)
      intro f _ fl fr
      apply hc f (mem_erase.mpr ⟨?_,mem_univ _⟩) trivial trivial
      rintro rfl
      rcases edge with rfl|rfl
      · exact (ne_of_mem_erase fl) rfl
      · exact (ne_of_mem_erase fr) rfl
    have same (v : Fin n) : c v=c z := by
      by_cases eq : v=a
      · exact avoid b (Or.inr rfl) v (eq ▸ nl e) off.2
      · exact avoid a (Or.inl rfl) v eq off.1
    exact (same u).trans (same w).symm

end DistinctCycleLengths.Stations
