module
public import DistinctCycleLengths.V2KernelBatches

/-! A long physical table can certify distinct cycles by the adjacent
integer keys after its short row blocks have computed their keys. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
noncomputable section

theorem ordered_keys {m n} (rows : List (KRow m n))
    (inc : (rows.map (fun r => edgeKey r.edges)).IsChain (· < ·)) :
    StrictMono (fun i : Fin rows.length => edgeKey rows[i].edges) := by
  have pair := List.isChain_iff_pairwise.mp inc
  rw [List.pairwise_map] at pair
  exact List.pairwise_iff_get.mp pair

end
end DistinctCycleLengths.V2.TwoState.Hull
