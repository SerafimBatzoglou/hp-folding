module

public import SquareHP.Bend
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The actual contact graph, with isolated H's included, is a forest on
    two-block inputs. Its component count is independent of the arm lengths. -/
@[expose] public section
namespace SquareHP

abbrev HPos (w : Word) := ↥(hs w)

namespace Fold
variable {w : Word} (f : Fold w) {k : ℕ}

def graph : SimpleGraph (HPos w) where
  Adj i j := j.val ∈ f.mates i.val
  symm := ⟨fun {i _} a => f.mate_symm i.property a⟩
  loopless := by
    constructor
    intro i h
    have a := (f.mem_mates.mp h).2.2
    rw [Adj, sub_self] at a
    exact (by decide : (0 : Site) ∉ dirs) a

instance : DecidableRel f.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (j.val ∈ f.mates i.val))

theorem degree (i : HPos w) : f.graph.degree i = (f.mates i.val).card := by
  have image : (f.graph.neighborFinset i).image Subtype.val = f.mates i.val := by
    ext j
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨r,adj,rfl⟩
      exact adj
    · intro a
      exact ⟨⟨j,(f.mem_mates.mp a).1⟩,a,rfl⟩
  rw [← image, Finset.card_image_of_injective _ Subtype.val_injective,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem edge_count : f.graph.edgeSet.ncard = f.score := by
  have count := f.graph.sum_degrees_eq_twice_card_edges
  simp_rw [f.degree] at count
  have all : (Finset.univ : Finset (HPos w)) = (hs w).attach := by ext; simp
  rw [all, Finset.sum_attach (hs w) (fun i => (f.mates i).card), f.sum_mates,
    SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at count
  omega

theorem forest (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w) :
    f.graph.IsAcyclic := by
  intro i c cyc
  let S := c.support.toFinset.image Subtype.val
  have sub : S ⊆ hs w := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact a.property
  have mem (a : HPos w) (ha : a ∈ c.support) : a.val ∈ S :=
    Finset.mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
  obtain ⟨v,hv,leaf⟩ := f.peel split cap priv S sub ⟨i.val,mem i c.start_mem_support⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  have h := List.mem_toFinset.mp ha
  let d := c.rotate a h
  have cycle : d.IsCycle := cyc.rotate h
  have inc (t) : (d.getVert t).val ∈ S :=
    mem _ ((c.mem_support_rotate_iff a h).mp (d.getVert_mem_support t))
  apply (not_lt_of_ge leaf)
  exact Finset.one_lt_card.mpr ⟨d.snd.val,
    Finset.mem_inter.mpr ⟨d.adj_snd cycle.not_nil,inc 1⟩,d.penultimate.val,
    Finset.mem_inter.mpr ⟨(d.adj_penultimate cycle.not_nil).symm,inc (d.length-1)⟩,
    fun e => cycle.snd_ne_penultimate (Subtype.ext e)⟩

theorem component_count (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w) :
    f.score + Nat.card f.graph.ConnectedComponent = (hs w).card := by
  have h := (f.forest split cap priv).ncard_edgeSet_add_card_connectedComponent
  have eq : Nat.card (HPos w) = (hs w).card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
  rw [f.edge_count, eq] at h
  exact h

theorem component_gap (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (b : Bool) : Nat.card f.graph.ConnectedComponent + (side w b).card =
        (side w (!b)).card + f.gap b := by
  have c := f.component_count split cap priv
  have t := f.gap_add_score cap b
  have e := Finset.card_union_of_disjoint (disjoint_side w b)
  rw [split_side] at e
  omega

end Fold
end SquareHP
