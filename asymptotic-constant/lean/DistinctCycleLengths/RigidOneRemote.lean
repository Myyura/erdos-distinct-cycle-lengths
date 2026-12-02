module
public import DistinctCycleLengths.RigidStarGain
public import DistinctCycleLengths.RigidSplitMarks

/-! If only one marked fragment has left the common vertex, reroute through
each other old spoke. The original marked cycles all use its sibling. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Ear
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

abbrev seg (r : E.pins.Piece) (a : Fin (E.pins.size r+1)) : Seg E.extended.inner := ⟨some r,a⟩
abbrev prior (r : E.pins.Piece) (a : Fin (E.pins.size r+1)) := E.pins.priorEdge ⟨r,a⟩

theorem seg_prior (r : E.pins.Piece) (a : Fin (E.pins.size r+1)) :
    E.extended.edge (E.seg r a)=M.edge (E.prior r a) := rfl

theorem seg_origin (r : E.pins.Piece) (a : Fin (E.pins.size r+1)) :
    (E.prior r a).1=E.pins.origin r := E.pins.prior_origin r a

theorem one_remote (simple : M.Simple) (simpN : E.extended.Simple) (r t : E.pins.Piece)
    (a : Fin (E.pins.size r+1)) (b : Fin (E.pins.size t+1)) (v : M.verts)
    (ij : E.pins.origin r≠E.pins.origin t) (vr : v∈M.label (E.pins.origin r))
    (vt : v∈M.label (E.pins.origin t)) (near : .inl v∈E.pins.pair M.graph r)
    (far : .inl v∉E.pins.pair M.graph t) :
    E.extended.excess≤((E.extended.drawnPairs (E.extended.edge (E.seg r a))
      (E.extended.edge (E.seg t b))).card:ℤ) := by
  let P := E.pins
  let N := E.extended
  let i := P.origin r
  let j := P.origin t
  let W := ((M.star v).erase i).erase j
  let atV (z : M.links) : N.links := some (P.atVertex M.graph z v)
  have inj : Function.Injective atV := by
    intro x y eq
    have h := congrArg P.origin (Option.some.inj eq)
    simpa only [P.at_origin] using h
  have touch (z) (h : v∈M.label z) : Sum.inl v∈N.label (atV z) := P.at_touches M.graph z v h
  have same : some r=atV i := congrArg some (P.at_unique M.graph M.noloop r v near)
  let A := (cyclePairs M.graph i j).image M.drawn
  have hA : A⊆N.drawnPairs (N.edge (E.seg r a)) (N.edge (E.seg t b)) := by
    intro s hs;obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨cyc,ci,cj⟩ := (mem_filter.mp hc).2
    apply M.drawn_pairs_mono N E.old_edges
    rw [E.seg_prior,E.seg_prior]
    apply M.draw_pair cyc
    · simpa only [E.seg_origin] using ci
    · simpa only [E.seg_origin] using cj
  have used (s) (hs : s∈A) : N.edge ⟨atV j,0⟩∈s := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    let l := P.atVertex M.graph j v
    change M.edge (E.prior l 0)∈M.drawn c
    rw [M.drawn_segment,E.seg_origin,P.at_origin]
    exact (mem_filter.mp hc).2.2.2
  have bound := N.star_gain simpN (E.seg r a) (E.seg t b) (atV j) (.inl v)
    near far (touch j vt) (by change some r≠atV j;rw [same];exact inj.ne ij)
    (W.image atV) (by
      intro z hz;obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨yj,yi,inc⟩ := (show y≠j ∧ y≠i ∧ y∈M.star v by simpa [W] using hy)
      refine ⟨touch _ (mem_filter.mp inc).2,?_,inj.ne yj⟩
      change atV y≠some r;rw [same];exact inj.ne yi) A hA used
  have hI : i∈M.star v := mem_filter.mpr ⟨mem_univ _,vr⟩
  have hJ : j∈(M.star v).erase i := mem_erase.mpr ⟨ij.symm,mem_filter.mpr ⟨mem_univ _,vt⟩⟩
  have ct := card_erase_add_one hJ
  have cu := card_erase_add_one hI
  have cw : W.card+2=(M.star v).card := by unfold W;omega
  have ca : A.card=(cyclePairs M.graph i j).card := card_image_of_injective _ M.drawn_injective
  have cb := M.adjacent_star_count simple i j ij v vr vt
  rw [card_image_of_injective _ inj,ca] at bound
  rw [E.excess]
  change M.excess+1≤((N.drawnPairs (N.edge (E.seg r a)) (N.edge (E.seg t b))).card:ℤ)
  omega

end DistinctCycleLengths.RigidApex.LinkModel.Ear
