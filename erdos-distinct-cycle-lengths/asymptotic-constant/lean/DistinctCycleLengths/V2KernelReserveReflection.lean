module
public import DistinctCycleLengths.V2KernelReserveChart
public import DistinctCycleLengths.V2KernelReserveHeight

/-! A physical spanning-tree chart, integer Walsh transform and
integer entropy score certify a baseline source on the decoded graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2CutCatalogue V2XorCatalogue V2C8Raw Kernels
set_option backward.isDefEq.respectTransparency false

private theorem bitDegree_eq {m n} (G : Edges m n) (w : ℕ) (v : Fin n) :
    bitDegree G w v=degree G (decode m w) v := by
  rw [bitDegree,Fin.sum_ofFn,degree,decode,sum_filter]

theorem topology_of_check {m n} (G : Edges m n) (a : Chart) (h : topologyCheck G a) :
    a.topology G := by
  simp only [topologyCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq,
    List.any_eq_true] at h
  simp only [Chart.topology,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  obtain ⟨⟨⟨nd,tree⟩,basis⟩,cover⟩ := h
  refine ⟨⟨⟨nd,?_⟩,?_⟩,?_⟩
  · intro e he f hf
    have off {i : Fin m} (z : i∈(a.indices m).toFinsetᶜ) : i∉a.indices m := by simpa using z
    have cut := ((tree e).resolve_left (off he) f).resolve_left (off hf)
    have bit (v : Fin n) : decide (v∈a.shore m n e)=(a.sides[e.val]?.getD 0).testBit v.val := by
      apply Bool.eq_iff_iff.mpr
      simp [Chart.shore,decode]
    unfold cutCheck at cut
    unfold crosses
    rw [bit,bit,beq_iff_eq.mp cut,beq_iff_eq]
  · intro p hp
    obtain ⟨ev,proj⟩ := basis p hp
    constructor
    · intro v
      rw [boundary,←bitDegree_eq,ZMod.natCast_eq_zero_iff_even,Nat.even_iff]
      exact ev v
    · ext e
      have bit := Bool.eq_iff_iff.mp (proj e)
      simpa [decode] using bit
  · intro e he
    obtain ⟨p,hp,eq⟩ := cover e he
    exact List.mem_map.mpr ⟨p,hp,eq⟩

theorem checked_of_integer {m n} (G : Edges m n) (a : Chart) (d : ℕ) (rs : List (ℕ × ℕ))
    (hd : 0<d) (h : sourceCheck G a d rs) : checked G a d rs := by
  obtain ⟨⟨⟨geom,mass⟩,odd⟩,score⟩ := (by simpa only [sourceCheck,Bool.and_eq_true] using h :
    ((topologyCheck G a=true ∧ _=true) ∧ _=true) ∧ _=true)
  simp only [checked,Bool.and_eq_true]
  exact ⟨⟨⟨topology_of_check G a geom,mass⟩,odd⟩,scoreOK_of_integer m n d rs hd mass score⟩

theorem raw_integer_reserve (g d : ℕ) (xs : List ℕ) (a : Chart) (paid : check g d xs)
    (ok : sourceCheck (packedEndpoints g) a d (pairs xs)) : HasReserve (kernelFromPacked g).graph 0 := by
  have hd : 0<d := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at paid
    exact paid.1.1.1.1
  exact raw_reserve g d xs a paid (checked_of_integer _ a d _ hd ok)

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
