module

public import SquareHP.Sacrifice

/-! Bound the total deficit by twice the number of odd-row sites
    at risk. This direction of the inequality does not use rigidity. -/
@[expose] public section
namespace SquareHP
namespace Fold
variable {w : Word} (f : Fold w)

theorem gap_le_damage (h : Capped w) (b : Bool) :
    f.gap b ≤ 2*(f.damaged b).card := by
  have u : 2*(f.damaged b).card = ∑ _ ∈ f.damaged b, (2:ℕ) := by simp [mul_comm]
  rw [← f.gap_exact h,u,damaged,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

end Fold

namespace Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

theorem odd_site {x : HPos B.schedule.tape.word} (h : evenIdx x.val = (!B.schedule.tape.firstColor)) :
    B.lineNo x % 2 = 1 := by
  have b : 11 ≤ (B.arm x).val := (Finset.mem_filter.mp (B.second.mp h)).2
  have := (row_range (B.arm x).isLt).2
  unfold lineNo
  omega

theorem protected_score {E : Finset ℕ}
    (protectedSite : ∀ x : HPos B.schedule.tape.word, B.lineNo x % 2 = 1 →
      ¬((B.lineNo x = 11 ∨ B.lineNo x = 13) ∧ B.loc x ∈ E) → f.Full x) :
    s.ceiling ≤ f.score + 4*E.card := by
  let V := f.damaged (!B.schedule.tape.firstColor)
  let code := fun i : Idx B.schedule.tape.word =>
    if hi : i ∈ hs B.schedule.tape.word then (B.lineNo ⟨i,hi⟩,B.loc ⟨i,hi⟩) else (0,0)
  have sub : Set.MapsTo code (↑V) (↑(({11,13}:Finset ℕ) ×ˢ E)) := by
    intro i hi
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hi
    obtain ⟨u,v⟩ := mem_side.mp m
    let x : HPos B.schedule.tape.word := ⟨i,u⟩
    have b : (B.lineNo x = 11 ∨ B.lineNo x = 13) ∧ B.loc x ∈ E := by
      by_contra bad
      have g : (f.mates i).card = 2 := protectedSite x (B.odd_site v) bad
      omega
    rw [Finset.mem_coe,Finset.mem_product]
    simp only [code,dite_eq_left u,Finset.mem_insert,Finset.mem_singleton]
    exact b
  have inj : Set.InjOn code (↑V) := by
    intro i hi j hj eq
    have u := (mem_side.mp (Finset.mem_filter.mp hi).1).1
    have v := (mem_side.mp (Finset.mem_filter.mp hj).1).1
    simp only [code,dite_eq_left u,dite_eq_left v,Prod.mk.injEq] at eq
    exact congrArg Subtype.val (B.loc_inj eq.1 eq.2)
  have b := Finset.card_le_card_of_injOn code sub inj
  rw [Finset.card_product,Finset.card_pair (by decide : (11:ℕ) ≠ 13)] at b
  have c := f.gap_le_damage B.schedule.tape.capped (!B.schedule.tape.firstColor)
  rw [s.deficit] at c
  unfold V at b
  omega

end Rails.Size.Program
end SquareHP
