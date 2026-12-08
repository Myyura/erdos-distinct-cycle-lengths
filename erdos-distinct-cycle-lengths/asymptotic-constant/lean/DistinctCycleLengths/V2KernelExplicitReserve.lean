module
public import DistinctCycleLengths.V2KernelReserveReflection
public import DistinctCycleLengths.V2KernelWideGeometry
public import DistinctCycleLengths.V2MaskCircuits

/-! Finite sources for the exceptional physical edge lists can have
more than twenty-one edges. The mask and cyclic walk have independent
integer encodings. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2MaskGraph V2XorCatalogue V2C8Raw Kernels Kernels.DiagonalScalar
set_option backward.isDefEq.respectTransparency false

theorem explicit_integer_reserve (g d : ℕ) (rs : List (ℕ × ℕ)) (codes : List ℕ) (a : Chart)
    (rep : supportCheck g d rs codes) (check : sourceCheck (packedEndpoints g) a d rs) :
    HasReserve (kernelFromPacked g).graph 0 := by
  simp only [supportCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at rep
  obtain ⟨⟨⟨⟨hd,same⟩,geo⟩,nd⟩,unit⟩ := rep
  have localOK (i : Fin rs.length) :
      simpleWide g (codes[i.val]'(same ▸ i.isLt)) rs[i].1 := by
    have such : i.val<(rs.zip codes).length := by rw [List.length_zip,←same,min_self];exact i.isLt
    have h := geo ((rs.zip codes)[i.val]) (List.getElem_mem such)
    simpa only [List.getElem_zip,Fin.getElem_fin] using h
  apply checked_reserve _ a d rs (checked_of_integer _ a d _ hd check) hd _ _ (fun e => unit e.val e.isLt)
  · intro i
    exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp (geometryWide (localOK i)))
  · have small (i : Fin rs.length) : rs[i].1<2^(size g) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (localOK i)).2
    rw [←List.ofFn_getElem_eq_map rs Prod.fst,List.nodup_ofFn] at nd
    intro i j sameWord
    exact nd (decode_injective_of_lt (small i) (small j) sameWord)

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
