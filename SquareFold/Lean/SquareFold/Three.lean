module

public import SquareFold.Triples
public import SquareFold.Choose

/-! The interval theorem for a minority of three. No restriction on
length, terminal letters or the number of H sites in the other parity. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP

def Covered (m : ℕ) : Prop :=
  ∀ j, eligible m j → ∀ n c g, valid (n := n) m j c g →
    (∀ i, g i ≤ 4) → ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g

def Remaining (a : ℕ) := ∀ m, a ≤ m → Covered m

theorem step {a : ℕ} (base : Covered a) (tail : Remaining (a+1)) : Remaining a := by
  intro m ge
  rcases ge.eq_or_lt with rfl|h
  · exact base
  exact tail _ h

theorem triple {n j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}
    (v : valid 3 j c g) (le : j ≤ 2) :
    ∃ p : Plan n, p.accepts g = true ∧ need 3 j (units g) ≤ p.value g := by
  obtain ⟨a,b,d,l,r,eq⟩ := three_ranks v.2.1
  subst c
  have hn := v.1
  rcases (show n=6 ∨ n=7 ∨ n=8 by omega) with rfl|rfl|rfl
  · exact Cover.adequate v le _ (checked6 a b d l r)
  · exact Cover.adequate v le _ (checked7 a b d l r)
  · exact Cover.adequate v le _ (checked8 a b d l r)

theorem covered_three : Covered 3 := fun _ e _ _ _ v _ => triple v e.2.2.1

theorem witnesses_of_four (tail : Remaining 4) : Witnesses :=
  fun m j e => step covered_three tail m e.1 j e

theorem hit {w : Word} {m j : ℕ} (h : Covered m) (e : eligible m j)
    (a : m ≤ lo w) (b : m+j ≤ hi w) :
    need m j (marks (sample w m j)).card ≤ (interval pick w).score := by
  have v := valid_sample e.1 a b
  obtain ⟨p,ok,wins⟩ := h j e _ _ _ (valid_lower v) (fun _ => digit_four _)
  rw [units_lower] at wins
  exact wins.trans ((dominates _ p ok).trans (realizes pick w m j e a b))

theorem short_guarantee {w : Word} (a : 3 ≤ lo w) (b : lo w ≤ 6)
    (h : Covered (lo w)) (f : Fold w) :
    3*f.score ≤ 8*(interval pick w).score := by
  by_cases le : hi w ≤ lo w+1
  · let j := hi w-lo w
    have ord : lo w ≤ hi w := min_le_max
    have eq : hi w = lo w+j := by unfold j; omega
    have q := hit h (j := j) (by unfold eligible; omega) le_rfl eq.ge
    rw [need,ite_eq_left (by omega)] at q
    exact adjusted_target f _ eq (marks_le (sample_sub w _ _)) q
  · have q := hit (w := w) h (j := 2) (by unfold eligible; omega) le_rfl (by omega)
    rw [need,ite_eq_right (by omega)] at q
    have z := capacity f
    unfold cap at z
    unfold rungTarget at q
    split at z <;> omega

/-- A constructive score guarantee against every legal competitor.
There are no further certificate or geometry hypotheses here. -/
theorem through_three (w : Word) (small : lo w ≤ 3) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  unfold smallSearch
  split
  · exact Fan.guarantee w ‹_› f
  exact short_guarantee (by omega) (by omega)
    (by rw [show lo w = 3 by omega]; exact covered_three) f

end SquareFold.Circle.Search
