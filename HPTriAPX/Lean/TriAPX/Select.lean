module
public import TriAPX.Clean

/-! Selection with an arbitrary set of already reserved P sites.
Each shared port incurs a cost of eleven units of doubled deficit
accounting, six on each side minus the port counted twice. -/
@[expose] public section
namespace TriAPX
open Finset

theorem reserve_cost (A B Q : Finset Site) :
    (A ∩ (Q ∪ B)).card + (B ∩ (Q ∪ A)).card ≤
    ((A ∪ B) ∩ Q).card + 2*(A ∩ B).card := by
  let S := A ∩ (Q ∪ B)
  let T := B ∩ (Q ∪ A)
  have u : S ∪ T ⊆ ((A ∪ B) ∩ Q) ∪ (A ∩ B) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,b⟩ := mem_inter.mp h
      rcases mem_union.mp b with m|m
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ a,m⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨a,m⟩)
    obtain ⟨a,b⟩ := mem_inter.mp h
    rcases mem_union.mp b with m|m
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_right _ a,m⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨m,a⟩)
  have i : S ∩ T ⊆ A ∩ B := by
    intro x hx
    obtain ⟨s,t⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp s).1,(mem_inter.mp t).1⟩
  have := card_le_card i
  have := (card_le_card u).trans (card_union_le _ _)
  have := card_union_add_card_inter S T
  change S.card + T.card ≤ _
  omega

/-- A certified family of clean components avoiding a prescribed set of ports. -/
structure Selection (P : Ports) (X Q : Finset Site) (F : Finset (Finset Site)) : Prop where
  clean : ∀ C ∈ F, Clean P X C ∧ Disjoint (C.biUnion P) Q
  cost : (X.biUnion P).card ≤ X.card + 11 * loss P X +
    6 * (X.biUnion P ∩ Q).card + 6 * F.card

variable {P : Ports} {X Y Q : Finset Site}

theorem Joined.select (c : Joined X) (p : External P X) (Q : Finset Site) :
    ∃ F, Selection P X Q F := by
  have b := c.port_cost p
  by_cases h : loss P X = 0 ∧ Disjoint (X.biUnion P) Q
  · refine ⟨{X},?_,?_⟩
    · intro C hC
      obtain rfl := mem_singleton.mp hC
      exact ⟨⟨Subset.refl _,c,fun _ hx _ _ _ => hx,h.1,fun _ hx _ _ _ => hx⟩,h.2⟩
    rw [card_singleton]
    omega
  refine ⟨∅,by simp,?_⟩
  by_cases d : loss P X = 0
  · have nz : 0 < (X.biUnion P ∩ Q).card := by
      by_contra hn
      refine h ⟨d,disjoint_left.mpr ?_⟩
      intro y hy hq
      exact hn (card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hq⟩⟩)
    omega
  omega

theorem Selection.combine (p : External P X) (s : Y ⊆ X) (c : ClosedIn Y X)
    {A B : Finset (Finset Site)}
    (a : Selection P Y (Q ∪ (X \ Y).biUnion P) A)
    (b : Selection P (X \ Y) (Q ∪ Y.biUnion P) B) : Selection P X Q (A ∪ B) := by
  have cover : X ⊆ Y ∪ (X \ Y) := (union_sdiff_of_subset s).ge
  have other : X ⊆ (X \ Y) ∪ Y := by rw [union_comm]; exact cover
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro C hC hD
    obtain ⟨x,hx⟩ := (a.clean C hC).1.joined.ne
    exact (mem_sdiff.mp ((b.clean C hD).1.sub hx)).2 ((a.clean C hC).1.sub hx)
  constructor
  · intro C hC
    rcases mem_union.mp hC with h|h
    · exact (a.clean C h).1.lift s c cover (a.clean C h).2
    exact (b.clean C h).1.lift sdiff_subset c.diff other (b.clean C h).2
  · have ka := a.cost
    have kb := b.cost
    have ku := card_union_add_card_inter (Y.biUnion P) ((X \ Y).biUnion P)
    have kr := reserve_cost (Y.biUnion P) ((X \ Y).biUnion P) Q
    rw [← union_biUnion, union_sdiff_of_subset s] at ku kr
    rw [loss_split p s c,card_union_of_disjoint dis]
    have := card_sdiff_add_card_eq_card s
    omega

theorem External.select (p : External P X) (Q : Finset Site) :
    ∃ F, Selection P X Q F := by
  induction X using Finset.strongInductionOn generalizing Q with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · by_cases c : Joined X
      · exact c.select p Q
      have notCross : ¬∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
          ∃ x ∈ X, x ∉ Y ∧ ∃ y ∈ Y, Adj x y := fun e => c ⟨ne,e⟩
      obtain ⟨Y,h⟩ := not_forall.mp notCross
      obtain ⟨s,h⟩ := not_imp.mp h
      obtain ⟨ny,h⟩ := not_imp.mp h
      obtain ⟨neq,h⟩ := not_imp.mp h
      have closed : ClosedIn Y X := by
        intro x hx y hy adj
        by_contra hn
        exact h ⟨x,hx,hn,y,hy,adj⟩
      obtain ⟨A,a⟩ := ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨s,neq⟩)
        (p.subset s) (Q ∪ (X \ Y).biUnion P)
      obtain ⟨B,b⟩ := ih _ (sdiff_ssubset s ny) (p.subset sdiff_subset) (Q ∪ Y.biUnion P)
      exact ⟨A ∪ B,a.combine p s closed b⟩
    · refine ⟨∅,by simp,?_⟩
      rw [not_nonempty_iff_eq_empty.mp ne]
      simp

end TriAPX
