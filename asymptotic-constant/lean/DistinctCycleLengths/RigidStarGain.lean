module
public import DistinctCycleLengths.RigidStarMarks

/-! Distinct spokes at the former common branch give distinct new marked cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (N : LinkModel F)

theorem star_gain (simple : N.Simple) (p q : Seg N.inner) (k : N.links) (v : N.verts)
    (near : v∈N.label p.1) (far : v∉N.label q.1) (sibling : v∈N.label k) (diff : p.1≠k)
    (J : Finset N.links) (spoke : ∀ j∈J,v∈N.label j ∧ j≠p.1 ∧ j≠k)
    (A : Finset (Finset F.Edge)) (old : A⊆N.drawnPairs (N.edge p) (N.edge q))
    (used : ∀ s∈A,N.edge ⟨k,0⟩∈s) :
    A.card+J.card≤(N.drawnPairs (N.edge p) (N.edge q)).card := by
  let B := N.drawnPairs (N.edge p) (N.edge q)
  have make (j : J) : ∃ c,Cycle N.graph c ∧ p.1∈c ∧ j.val∈c ∧ q.1∈c :=
    N.adjacent_raw simple p.1 j.val q.1 (spoke j.val j.property).2.1.symm v near (spoke _ j.property).1 far
  let c (j : J) := (make j).choose
  have spec (j : J) := (make j).choose_spec
  have count : J.attach.card≤(B\A).card := by
    apply card_le_card_of_injOn (fun j => N.drawn (c j))
    · intro j _
      obtain ⟨cyc,ip,jj,iq⟩ := spec j
      refine mem_sdiff.mpr ⟨N.draw_pair cyc p q ip iq,?_⟩
      intro assumed
      have ks := (N.drawn_segment (c j) ⟨k,0⟩).mp (used _ assumed)
      exact N.exclude_third (spoke _ j.property).2.1.symm diff (spoke _ j.property).2.2 near
        (spoke _ j.property).1 sibling cyc ip jj ks
    · intro j _ z _ eq
      by_contra different
      have ds : j.val≠z.val := fun h => different (Subtype.ext h)
      obtain ⟨cyc,ip,jj,_⟩ := spec j
      have zz : z.val∈c j := N.drawn_injective eq ▸ (spec z).2.2.1
      exact N.exclude_third (spoke _ j.property).2.1.symm (spoke _ z.property).2.1.symm ds near
        (spoke _ j.property).1 (spoke _ z.property).1 cyc ip jj zz
  have total := card_sdiff_add_card_eq_card old
  rw [card_attach] at count
  change (B\A).card+A.card=B.card at total
  change _≤B.card
  omega

end DistinctCycleLengths.RigidApex.LinkModel
