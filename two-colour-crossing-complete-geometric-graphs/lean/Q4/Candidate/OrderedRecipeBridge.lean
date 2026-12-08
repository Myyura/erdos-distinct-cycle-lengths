import Q4.Candidate.ConstructionBitRecipeOrdered

/-! Eliminate the harmless length casts between a computed field table and
the actual source-indexed recipe before identifying the complete copy list. -/
namespace Q4.Candidate.OrderedRecipeBridge
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ProgramCount

def fieldEntry {S : ℕ} (fs : List FieldRow) (hlen : fs.length=S) (j : Fin S) : FieldRow :=
  fs.get ⟨j.val,by rw [hlen]; exact j.isLt⟩

theorem ordered_recipe_decode {S : ℕ} (A T : SignedWord) (fs : List FieldRow)
    (hlen : fs.length=S) (gaps : ℕ) (d : Recipe S)
    (hd : fieldRecipe A T (fieldEntry fs hlen) gaps=d) :
    (orderedRecipeCatalog A T gaps fs).result.map Key.decode=(ComputedRecipe.labels d gaps).map labelKey := by
  subst S
  have hat : fieldEntry fs rfl=fs.get := by funext j; rfl
  rw [hat] at hd
  rw [orderedRecipeCatalog_decoded,hd]

theorem ordered_recipe_card {S : ℕ} (A T : SignedWord) (fs : List FieldRow)
    (hlen : fs.length=S) (gaps : ℕ) (d : Recipe S)
    (hd : fieldRecipe A T (fieldEntry fs hlen) gaps=d) :
    Fintype.card (Label (fieldRecipe A T fs.get gaps) gaps)=Fintype.card (Label d gaps) := by
  have he := congrArg List.length (ordered_recipe_decode A T fs hlen gaps d hd)
  simpa only [List.length_map,orderedRecipeCatalog_card,ComputedRecipe.labels_length] using he

#print axioms ordered_recipe_decode
#print axioms ordered_recipe_card
end Q4.Candidate.OrderedRecipeBridge
