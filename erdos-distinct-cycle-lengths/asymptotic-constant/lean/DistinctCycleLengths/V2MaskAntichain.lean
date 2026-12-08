module
public import DistinctCycleLengths.V2MaskCertificate

/-! For a finite collection of binary words, its minimal nonzero supports
are the unique antichain whose non-strict supersets cover every nonzero
word in the collection. This permits batched, bit-parallel verification. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh Mesh.EarCount V2XorCatalogue V2CutCatalogue

def contained (a b : ℕ) : Prop := a &&& b = a

theorem contained_trans {a b c : ℕ} (h : contained a b) (g : contained b c) : contained a c := by
  change a &&& c = a
  calc
    _ = (a &&& b) &&& c := congrArg (· &&& c) h.symm
    _ = a &&& (b &&& c) := Nat.and_assoc ..
    _ = a := (congrArg (a &&& ·) g).trans h

theorem contained_antisymm {a b : ℕ} (h : contained a b) (g : contained b a) : a = b :=
  h.symm.trans ((Nat.and_comm ..).trans g)

theorem minimal_of_antichain (space proposed : List ℕ)
    (inside : ∀ a ∈ proposed, a ∈ space)
    (fixed : ∀ a ∈ space, a ∈ proposed ↔ a ≠ 0 ∧ ∀ b ∈ proposed, contained b a → b = a) :
    ∀ w ∈ space, w ∈ proposed ↔ minimalWord space w := by
  intro w hw
  simp only [minimalWord,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro hit
    obtain ⟨nz,irred⟩ := (fixed w hw).mp hit
    refine ⟨nz,fun a ha => ?_⟩
    by_cases z : a = 0
    · exact .inl (.inl z)
    by_cases sub : contained a w
    · by_cases member : a ∈ proposed
      · exact .inl (.inr (irred a member sub))
      · have fail := mt (fixed a ha).mpr member
        simp only [z,ne_eq,not_false_eq_true,true_and,not_forall] at fail
        obtain ⟨b,hb,small,strict⟩ := fail
        have eq := irred b hb (contained_trans small sub)
        exact .inl (.inr (contained_antisymm sub (eq ▸ small)))
    · exact .inr sub
  · rintro ⟨nz,irred⟩
    refine (fixed w hw).mpr ⟨nz,fun a ha sub => ?_⟩
    rcases irred a (inside a ha) with (z|same) | off
    · exact ((fixed a (inside a ha)).mp ha).1.elim z
    · exact same
    · exact (off sub).elim

theorem antichain_circuits (G : Edges m n) (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree = {p.1})
    (cover : ∀ e ∉ tree, e ∈ fs.map Prod.fst)
    (bounded : ∀ w ∈ span fs, w < 2^m) (proposed : List ℕ)
    (inside : ∀ a ∈ proposed, a ∈ span fs)
    (fixed : ∀ a ∈ span fs, a ∈ proposed ↔ a ≠ 0 ∧ ∀ b ∈ proposed, contained b a → b = a) :
    MaskList G proposed := by
  have expected := mask_circuits _ _ _ cuts fs basis cover bounded
  unfold MaskList at expected ⊢
  rw [← expected]
  ext S
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter]
  have equivalent := minimal_of_antichain _ _ inside fixed
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨w,⟨inside w h,(equivalent _ (inside _ h)).mp h⟩,rfl⟩
  · rintro ⟨w,⟨hw,h⟩,rfl⟩
    exact ⟨w,(equivalent w hw).mpr h,rfl⟩

end DistinctCycleLengths.V2MaskGraph
