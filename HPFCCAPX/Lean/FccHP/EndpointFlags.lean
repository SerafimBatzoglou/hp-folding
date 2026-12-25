module

public import FccHP.RootNames

/-! The endpoints flagged by the coding proof are exactly the
complement of the selected leaves, expressed in word coordinates. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding
variable {r h g D : ℕ} {V : Type} {G : Tripartite V g} {w : Word} {pos : 0 < r^4}
  {fam : Family (r^4) (packets r h) g} {f : Fold w}
  {gen : Rules r} {root : V → Symbol r h}
variable {a : (G.family (code gen root)).Layout pos w}
  {A : Finset (Stream g × Address r h)}

def flags (r h : ℕ) (A : Finset (Stream g × Address r h)) :=
  ((Finset.univ : Finset (Stream g × Address r h)) \ A).image (leaf r h)

theorem live (x : Endpoint g (packets r h)) (ok : x ∉ flags r h A) :
    (streamOf x,time x) ∈ A := by
  by_contra miss
  exact ok (Finset.mem_image.mpr
    ⟨node x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,miss⟩,endpoint_eta x⟩)

theorem flag_count (b : Budget r h D (Fintype.card (Stream g)*packets r h) A.card) :
    (flags r h A).card*2^r ≤ 192*D*g*packets r h := by
  rw [flags,Finset.card_image_of_injective _ leaf_inj,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin]
  apply b.total.trans_eq
  rw [stream_count,show 192 = 6*32 by decide]
  ac_rfl

theorem flags_consistent
    (ok : Leaves gen (positions a f) (root ∘ G.vertex) G.vertex A) :
    G.Consistent (code gen root) a f (flags r h A) := by
  intro x y hx hy near sym
  have m := live x hx
  have n := live y hy
  have loc : (positions a f).site (streamOf y) (time y) ∈
      box (4*scale r 0) ((positions a f).site (streamOf x) (time x)) := by
    change atSite a f (endpoint (streamOf y) (time y)) ∈
      box (4*scale r 0) (atSite a f (endpoint (streamOf x) (time x)))
    rw [endpoint_eta,endpoint_eta,scale]
    exact box_mono near (by omega)
  have eq : emit gen h ((root ∘ G.vertex) (streamOf x)) (time x) =
      emit gen h ((root ∘ G.vertex) (streamOf y)) (time y) := by
    simp only [Function.comp_apply,node_name]
    exact sym
  have e := ok _ m _ n loc eq
  change (G.vertex (streamOf x),time x) = (G.vertex (streamOf y),time y) at e
  rw [node_name,node_name] at e
  exact Prod.mk.inj e

end FccHP.Tripartite
