module

public import FccHP.SplitDegree

/-! Use strict majority, breaking ties toward false. Expansion will be
proved by bounding the minority size by the number of disagreeing ports. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

def group (F : Formula v l) (u : Occ l → Bool) (z : Fin v) (t : Bool) :=
  (fiber F z).filter (fun x => u x = t)

def vote (F : Formula v l) (u : Occ l → Bool) (z : Fin v) :=
  decide ((group F u z false).card < (group F u z true).card)

def altered (F : Formula v l) (u : Occ l → Bool) :=
  Finset.univ.filter (fun x => u x ≠ vote F u (F.name x))

def broken (W : Wiring l D) (u : Occ l → Bool) :=
  Finset.univ.filter (fun e => u e.1 ≠ u (W e).1)

def Expands (F : Formula v l) (W : Wiring l D) :=
  ∀ u, (altered F u).card ≤ (broken W u).card

def failed (F : Formula v l) (u : Occ l → Bool) :=
  Finset.univ.filter (fun k => ¬ ∃ d : Fin 3, u (k,d) = F.sign (k,d))

theorem round_bound (F : Formula v l) (u : Occ l → Bool) :
    (failures F (vote F u)).card ≤ (failed F u).card + (altered F u).card := by
  have sub : failures F (vote F u) ⊆ failed F u ∪ (altered F u).image Prod.fst := by
    intro k h
    by_cases e : k ∈ failed F u
    · exact Finset.mem_union_left _ e
    obtain ⟨d,t⟩ : ∃ d : Fin 3, u (k,d) = F.sign (k,d) := by simpa [failed] using e
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k,d),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => ?_⟩,rfl⟩)
    exact (Finset.mem_filter.mp h).2 ⟨d,eq.symm.trans t⟩
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left Finset.card_image_le _)

end FccHP.Clause.Split
