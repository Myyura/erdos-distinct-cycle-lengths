module
public import DistinctCycleLengths.V2C8CatalogueIndex

/-! Each of the twenty groups of sixteen data files has 400 consecutive
entries in the numbering of the diagonal catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2C8Raw

def Sector (s : Nat) := ∀ j : Fin 16, Group (16*s+j.val)

theorem all_of_sectors (h : ∀ s : Fin 20, Sector s.val) (i : Fin 8000) :
    Witness (graphAt i.val) := by
  let s : Fin 20 := ⟨i.val / 400,by omega⟩
  let j : Fin 16 := ⟨(i.val/25) % 16,Nat.mod_lt _ (by decide)⟩
  let k : Fin 25 := ⟨i.val%25,Nat.mod_lt _ (by decide)⟩
  have row := h s j k
  have eq : 25*(16*s.val+j.val)+k.val=i.val := by dsimp [s,j,k]; omega
  rw [eq] at row
  exact row

end DistinctCycleLengths.V2C8Raw
