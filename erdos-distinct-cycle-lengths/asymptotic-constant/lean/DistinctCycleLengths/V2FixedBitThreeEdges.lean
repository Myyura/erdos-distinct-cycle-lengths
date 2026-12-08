module
public import DistinctCycleLengths.V2FixedBitCatalogue
public import DistinctCycleLengths.V2FixedBitSourceSound
public import DistinctCycleLengths.V2MaskSums

/-! A connected even support can revisit a four-valent vertex. A true
cycle never contains three distinct edges incident to the same vertex. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Mesh Finset RawBasis V2XorCatalogue

def hasEnd {m n : Nat} (g : Edges m n) (v : Fin n) (e : Fin m) := (g e).1=v ∨ (g e).2=v

theorem no_three_edges {m n : Nat} (g : Edges m n) (S : Finset (Fin m)) (v : Fin n)
    (e f k : Fin m) (ef : e≠f) (ek : e≠k) (fk : f≠k)
    (he : hasEnd g v e) (hf : hasEnd g v f) (hk : hasEnd g v k)
    (cy : S∈cycles g) : ¬(e∈S ∧ f∈S ∧ k∈S) := by
  rintro ⟨es,fs,ks⟩
  have deg := (mem_filter.mp cy).2
  simp only [isCycleSet,Bool.and_eq_true,decide_eq_true_eq] at deg
  have supportV : v∈support g S := by
    rcases he with left|right
    · exact left ▸ mem_union_left _ (mem_image_of_mem _ es)
    · exact right ▸ mem_union_right _ (mem_image_of_mem _ es)
  let incid := fun a : Fin m => (if (g a).1=v then 1 else 0) + (if (g a).2=v then 1 else 0)
  have pos (a : Fin m) (h : hasEnd g v a) : 1 ≤ incid a := by
    rcases h with left|right
    · simp [incid,left]
    · simp [incid,right]
  have small : ({e,f,k}:Finset (Fin m)) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    exact hz.elim (fun t => t ▸ es) (fun t => t.elim (fun a => a ▸ fs) (fun a => a ▸ ks))
  have lower := Finset.sum_le_sum_of_subset_of_nonneg small (f:=incid) (fun i _ _ => Nat.zero_le _)
  have total : (∑i∈S,incid i)=2 := deg.2 v supportV
  have sum : (∑i∈({e,f,k}:Finset (Fin m)),incid i)=incid e+incid f+incid k := by
    simp [ef,ek,fk,Nat.add_assoc]
  rw [sum,total] at lower
  have := pos e he
  have := pos f hf
  have := pos k hk
  omega

def trim (t x y z : Nat) := t ^^^ (t &&& x &&& y &&& z)

theorem trimmed_masks (a : Shape) (h : a.checked) (unique : (a.basis.map Prod.fst).Nodup)
    (v : Fin (a.lastVertex+1)) (e f k : Fin a.edges.length) (ef : e≠f) (ek : e≠k) (fk : f≠k)
    (he : hasEnd a.layout.graph v e) (hf : hasEnd a.layout.graph v f) (hk : hasEnd a.layout.graph v k)
    (t : Nat) (tapeEq : t=trim (fullTape a) (column e.val a.basis) (column f.val a.basis)
      (column k.val a.basis)) : List.Subperm (a.complete h unique).data.masks
      ((livePositions a.basis.length t).map (ShapeWord a)) := by
  apply masks_subperm_of_kept a h unique t
  intro j legal cyc
  let S := decode a.edges.length (ShapeWord a j)
  have bit (i : Fin a.edges.length) : (column i.val a.basis).testBit j=true ↔ i∈S := by
    simp [S,decode,column_word a h j i.val legal]
  have live : (fullTape a).testBit j=true := by
    rw [full_tape]
    exact cycle_kept a.layout.graph _ S cyc _ j _ (by simp [legal]) bit
  have prohibited := no_three_edges a.layout.graph S v e f k ef ek fk he hf hk cyc
  rw [←bit e,←bit f,←bit k] at prohibited
  rw [tapeEq]
  simp only [trim,Nat.testBit_xor,Nat.testBit_and,live,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  revert prohibited
  cases (column e.val a.basis).testBit j <;> cases (column f.val a.basis).testBit j <;>
    cases (column k.val a.basis).testBit j <;> decide

end DistinctCycleLengths.FixedBitSlice
