module
public import DistinctCycleLengths.V2AreaTree
public import DistinctCycleLengths.V2HullCoverage

/-! Composition lemmas for independently checked pieces of the area integral. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
noncomputable section

def Tile (ps : List QPoint) (a b : ℚ) (L R : Interval) (bound : ℚ) : Prop :=
  Encloses L (exponential a) → Encloses R (exponential b) →
    (∫ t in (a:ℝ)..b, hullPrice ps t) ≤ (bound:ℝ)

theorem tile_of_tree {ps a b L R bound} (tree : AreaTree) (ab : a<b)
    (ok : tree.valid ps a b L R = true) (h : tree.bill ps a b L R ≤ bound) :
    Tile ps a b L R bound := fun hl hr =>
  (tree.sound ps ab hl hr ok).trans (by exact_mod_cast h)

theorem tile_join {ps a m b L M R l r bound}
    (left : Tile ps a m L M l) (right : Tile ps m b M R r)
    (hm : m=(a+b)/2)
    (check : 0 ≤ L.lo ∧ 0 ≤ R.lo ∧ 0 ≤ M.hi ∧ M.lo^2 ≤ L.lo*R.lo ∧ L.hi*R.hi ≤ M.hi^2)
    (sum : l+r ≤ bound) : Tile ps a b L R bound := by
  subst m
  intro hl hr
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := check
  have mid := midpoint_enclosed hl hr ⟨a₁,a₂,a₃⟩ ⟨a₄,a₅⟩
  have c := hull_continuous ps
  rw [←intervalIntegral.integral_add_adjacent_intervals (b := (↑((a+b)/2):ℝ))
    (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
  exact (add_le_add (left hl mid) (right mid hr)).trans (by exact_mod_cast sum)

end
end DistinctCycleLengths.V2.TwoState.Hull
