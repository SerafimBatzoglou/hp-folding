module

public import FccHP.ClauseFull

/-! Variable, literal, filler and alternative degrees are at most 2, 3, 6 and 4. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

theorem degree_private (F : Formula v l) (d : Fin 3) (h : d = 0 ∨ d = 1) (k : Fin l) (t : Fin 3) :
    (hits F d (pair l (.inr (k,t)))).card ≤ 6 := by
  rcases slots t with rfl | ⟨q,rfl⟩
  · let u := Finset.univ.image (fun t : Fin 3 => special (k,t))
    have sub : hits F d (pair l (.inr (k,0))) ⊆ u := by
      intro i a
      rcases as_private h (Finset.mem_filter.mp a).2 with ⟨⟨j,t⟩,rfl,b⟩ | ⟨y,r,c,rfl,b⟩
      · obtain rfl : j = k := congrArg Prod.fst b
        exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
      exact absurd (congrArg Prod.snd b) (slot_ne_zero r)
    exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans (by simp)
  let u := Finset.univ.image (fun t : Fin 3 × Bool => fill (k,t.1) q t.2)
  have sub : hits F d (pair l (.inr (k,slot q))) ⊆ u := by
    intro i a
    rcases as_private h (Finset.mem_filter.mp a).2 with ⟨y,rfl,b⟩ | ⟨⟨j,t⟩,r,c,rfl,b⟩
    · exact absurd (congrArg Prod.snd b.symm) (slot_ne_zero q)
    obtain rfl : j = k := congrArg Prod.fst b
    obtain rfl : r = q := slot_inj (congrArg Prod.snd b)
    exact Finset.mem_image.mpr ⟨(t,c),Finset.mem_univ _,rfl⟩
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans (by simp)

theorem degree_alt (F : Formula v l) (x : Occ l) (b : Bool) :
    (hits F 2 (alt l (x,b))).card ≤ 4 := by
  let u : Finset _ := {choice x (!b),special x,fill x true b,fill x false b}
  have sub : hits F 2 (alt l (x,b)) ⊆ u := by
    intro i a
    have e := (Finset.mem_filter.mp a).2
    rcases split_row i with ⟨y,c,rfl⟩ | ⟨y,rfl⟩ | ⟨y,r,c,rfl⟩
    · rw [choice_2] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((alt _).injective e)
      simp [u]
    · rw [special_2] at e
      obtain rfl : y = x := congrArg Prod.fst ((alt _).injective e)
      simp [u]
    rw [fill_2] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((alt _).injective e)
    cases r <;> simp [u]
  apply (Finset.card_le_card sub).trans
  unfold u
  apply (Finset.card_insert_le _ _).trans
  have := Finset.card_insert_le (special x) ({fill x true b,fill x false b} : Finset _)
  have a : ({fill x true b,fill x false b} : Finset _).card ≤ 2 := Finset.card_le_two
  omega

theorem bounded (F : Formula v l) : Torus.Bounded (scheme F) := by
  intro d i
  by_cases h : d = 0 ∨ d = 1
  · obtain ⟨x | ⟨k,t⟩,rfl⟩ := (pair l).surjective i
    · exact (degree_var F d h x).trans (by decide)
    exact degree_private F d h k t
  obtain rfl : d = 2 := by rcases three d with a | a | a <;> tauto
  obtain ⟨⟨x,b⟩,rfl⟩ := (alt l).surjective i
  exact (degree_alt F x b).trans (by decide)

end FccHP.Clause
