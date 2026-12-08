module
public import DistinctCycleLengths.StructureOpenTransfer

/-! Relabelling, changing edge orientations, and restricting a network to
a subgraph give exact rooted transfers. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount
open scoped Classical
variable {E V F X : Type*} {g : E→V×V} {h : F→X×X}

theorem EndpointEmbedding.moment_map (L : EndpointEmbedding g h) (s : Finset E) (c : X→ZMod 2) :
    moment h (s.map L.edge) c = moment g s (c ∘ L.vertex) := by
  rw [moment,sum_map]
  apply sum_congr rfl
  intro e _
  rcases L.incidence e with eq|eq
  · rw [←eq]; rfl
  · have q := congrArg Prod.swap eq
    change (onEnds L.vertex (g e)).swap = h (L.edge e) at q
    rw [←q]
    apply add_comm

def EndpointEmbedding.openTransfer (L : EndpointEmbedding g h) (u v : V) :
    OpenTransfer g u v h (L.vertex u) (L.vertex v) := by
  let gr (e : E) : Finset F := {L.edge e}
  have map (s : Finset E) : s.biUnion gr=s.map L.edge := by ext; simp [gr,eq_comm]
  refine ⟨gr,fun _ => singleton_nonempty _,fun a b ne => by simpa [gr] using L.edge.injective.ne ne,?_,?_⟩
  · intro s p source c
    rw [map,L.moment_map]
    exact source (c ∘ L.vertex)
  · intro s t p sub target
    let S := s.filter (fun e => L.edge e∈t)
    have recover : S.map L.edge=t := by
      ext a
      constructor
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp he).2
      · intro ha
        have hin := sub ha
        rw [map] at hin
        obtain ⟨e,he,rfl⟩ := mem_map.mp hin
        exact mem_map.mpr ⟨e,mem_filter.mpr ⟨he,ha⟩,rfl⟩
    refine ⟨S,filter_subset ..,(map S |>.trans recover).symm,?_⟩
    intro c
    let f := Function.extend L.vertex c (fun _ => 0)
    have onImage (v : V) : f (L.vertex v)=c v := L.vertex.injective.extend_apply ..
    have z := target f
    rw [←recover,L.moment_map,show f ∘ L.vertex=c from funext onImage,onImage,onImage] at z
    exact z

theorem Flow.flip {u v : V} {s : Finset E} {p : ZMod 2} (z : Flow g u v s p) : Flow g v u s p :=
  fun c => (z c).trans (congrArg (p*·) (add_comm ..))

def OpenTransfer.flip {u v : V} {x y : X} (L : OpenTransfer g u v h x y) : OpenTransfer g u v h y x where
  group := L.group
  nonempty := L.nonempty
  disjoint := L.disjoint
  forward s p flow := (L.forward s p flow).flip
  backward s t p sub flow := L.backward s t p sub flow.flip

def OpenTransfer.retarget {u v : V} {x y a b : X} (L : OpenTransfer g u v h x y)
    (hx : x=a) (hy : y=b) : OpenTransfer g u v h a b where
  group := L.group
  nonempty := L.nonempty
  disjoint := L.disjoint
  forward s p f := by simpa only [←hx,←hy] using L.forward s p f
  backward s t p sub f := L.backward s t p sub (by simpa only [hx,hy] using f)

end DistinctCycleLengths.Structure
